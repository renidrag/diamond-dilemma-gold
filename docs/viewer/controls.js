"use strict";

(() => {
  const get = id => document.getElementById(id);
  const viewer = get("viewer"), canvas = get("surface");
  const board = GoldModel.read(GOLD_DATA.examples[0].board);
  const loop = board.lines[0];
  if (board.placed !== 160 || board.lines.length !== 1 || loop.ends.length ||
      loop.trace.length !== 365 || new Set(loop.trace.map(t => t.segment)).size !== 365) {
    throw new Error("The Gold solution did not pass the single-loop check.");
  }
  const start = {yaw: 30, tilt: 7, roll: -6};
  const surface = GoldSurface.create(canvas, board, start);
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");
  const pointers = new Map();
  let selected = null, zoom = 1, flat = false, folding = false;
  let animation = 0, paint = 0, expanded = false, origin;
  let contextLost = false;

  function draw() {
    paint = 0;
    if (contextLost || !canvas.clientWidth || !canvas.clientHeight) return;
    surface.draw(selected);
    // Leave the linked PNG in place until a full frame has been drawn.
    if (!viewer.classList.contains("ready")) viewer.classList.add("ready");
  }
  function invalidate() {
    if (!paint) paint = requestAnimationFrame(draw);
  }
  function select(cell) {
    selected = cell;
    get("selection").hidden = cell === null;
    get("hint").hidden = cell !== null;
    if (cell !== null) {
      const tile = board.placements[cell];
      get("piece").textContent = "Piece " + tile.label;
      get("piece").title = "Face " + GOLD_DATA.cells[cell].face;
    }
    invalidate();
  }
  function update() {
    viewer.classList.toggle("flat", flat);
    viewer.classList.toggle("magnified", zoom > 1);
    const hint = flat ? (zoom > 1 ? "Drag to pan" : "Select a piece") : "Drag to rotate";
    get("hint").querySelector("span").textContent = hint;
    get("hint").querySelector("use").setAttribute("href", flat ? "#net" : "#drag");
    get("zoom-out").disabled = folding || zoom <= 0.75;
    get("zoom-in").disabled = folding || zoom >= 4;
    const button = get("fold-view");
    button.disabled = folding;
    button.querySelector("use").setAttribute("href", flat ? "#cube" : "#net");
    button.querySelector("span").textContent = flat ? "Fold" : "Unfold";
    canvas.setAttribute("aria-label", flat ? "Unfolded Diamond Dilemma Gold solution" :
      "Diamond Dilemma Gold solution in three dimensions");
  }
  function magnify(value) {
    if (folding) return;
    zoom = Math.min(4, Math.max(.75, value));
    surface.zoom(zoom);
    update();
    invalidate();
  }
  function reset() {
    cancelAnimationFrame(animation);
    folding = flat = false;
    surface.unfold(0);
    select(null);
    magnify(1);
  }
  function fold() {
    if (folding) return;
    magnify(1);
    select(null);
    flat = !flat;
    folding = true;
    update();
    const from = flat ? surface.getAngles() : null;
    const begin = performance.now();
    function frame(now) {
      const t = reduced.matches ? 1 : Math.min(1, Math.max(0, now - begin) / 900);
      const ease = t * t * (3 - 2 * t);
      surface.unfold(flat ? ease : 1 - ease, from);
      if (t < 1) {
        animation = requestAnimationFrame(frame);
      } else {
        folding = false;
        update();
      }
      draw();
    }
    animation = requestAnimationFrame(frame);
  }

  function expand(enable) {
    expanded = enable;
    document.documentElement.classList.toggle("viewing", enable);
    viewer.classList.toggle("expanded", enable);
    const title = enable ? "Exit expanded view" : "Expand viewer";
    get("expand-view").setAttribute("aria-label", title);
    get("expand-view").title = title;
    get("expand-view").querySelector("use").setAttribute("href", enable ? "#shrink" : "#expand");
    // Keep the same canvas state when entering or leaving the enlarged view.
    for (const element of document.querySelectorAll(".intro,.story,.skip")) {
      element.inert = enable;
    }
    if (enable) {
      viewer.setAttribute("role", "dialog");
      viewer.setAttribute("aria-modal", "true");
    } else {
      viewer.removeAttribute("role");
      viewer.removeAttribute("aria-modal");
    }
    (enable ? canvas : get("expand-view")).focus({preventScroll: true});
    invalidate();
  }
  get("expand-view").onclick = () => expand(!expanded);
  get("fold-view").onclick = fold;
  get("dismiss").onclick = () => select(null);
  get("reset-view").onclick = reset;
  get("zoom-in").onclick = () => magnify(zoom * 1.25);
  get("zoom-out").onclick = () => magnify(zoom / 1.25);
  function move(dx, dy) {
    if (flat) {
      if (zoom > 1) surface.pan(dx, dy);
    } else {
      const speed = Math.PI / Math.max(230, Math.min(canvas.clientWidth, canvas.clientHeight) * .9 * zoom);
      surface.turn(dx * speed, dy * speed);
    }
    invalidate();
  }
  function gap() {
    const [a,b] = pointers.values();
    return Math.hypot(a.clientX-b.clientX,a.clientY-b.clientY);
  }
  canvas.addEventListener("pointerdown", event => {
    if (folding || event.button !== 0) return;
    canvas.setPointerCapture(event.pointerId);
    pointers.set(event.pointerId, event);
    origin = pointers.size === 1 ? event : null;
  });
  canvas.addEventListener("pointermove", event => {
    const old = pointers.get(event.pointerId);
    if (!old || folding) return;
    const before = pointers.size === 2 ? gap() : 0;
    pointers.set(event.pointerId, event);
    if (before > 0) magnify(zoom * gap() / before);
    else if (pointers.size === 1) {
      if (origin && Math.hypot(event.clientX - origin.clientX, event.clientY - origin.clientY) < 4) return;
      move(event.clientX - (origin || old).clientX, event.clientY - (origin || old).clientY);
      origin = null;
    }
  });
  function release(event) {
    if (!pointers.delete(event.pointerId)) return;
    if (event.type === "pointerup" && origin && !folding) {
      const rect = canvas.getBoundingClientRect();
      const cell = surface.hit(event.clientX - rect.left, event.clientY - rect.top);
      select(cell === selected ? null : cell);
    }
    origin = null;
  }
  for (const type of ["pointerup","pointercancel","lostpointercapture"]) canvas.addEventListener(type, release);
  canvas.addEventListener("wheel", event => {
    if (event.ctrlKey || event.metaKey || expanded) {
      event.preventDefault();
      magnify(zoom * Math.exp(-event.deltaY * .003));
    }
  }, {passive: false});
  canvas.addEventListener("keydown", event => {
    if (event.altKey || event.metaKey || event.ctrlKey || folding) return;
    const offset = event.shiftKey ? 52 : 20;
    switch (event.key) {
      case "ArrowLeft": move(-offset,0); break;
      case "ArrowRight": move(offset,0); break;
      case "ArrowUp": move(0,-offset); break;
      case "ArrowDown": move(0,offset); break;
      case "=": case "+": magnify(zoom * 1.25); break;
      case "-": magnify(zoom / 1.25); break;
      case "Home": reset(); break;
      default: return;
    }
    event.preventDefault();
  });
  document.addEventListener("keydown", event => {
    if (event.key === "Escape") {
      if (expanded) expand(false);
      else select(null);
    }
  });
  canvas.addEventListener("contextlost", () => {
    contextLost = true;
    viewer.classList.remove("ready");
    if (expanded) expand(false);
  });
  canvas.addEventListener("contextrestored", () => {
    contextLost = false;
    invalidate();
  });
  window.addEventListener("pageshow", event => {
    if (event.persisted) invalidate();
  });
  update();
  new ResizeObserver(invalidate).observe(canvas);
  draw();
})();
