"use strict";
(() => {
  // This script runs after the viewer. Only load a diagram at the top if
  // the viewer failed to draw, or loses its drawing context later.
  const viewer = document.getElementById("viewer");
  const fallback = document.getElementById("fallback");
  const diagram = document.querySelector("#unfolded-solution picture");
  // Open the browser's chosen image at full size, reusing its download.
  // The separate download link always points to the original PNG.
  function linkFullSize(picture) {
    const image = picture.querySelector("img");
    function loaded() {
      if (!image.currentSrc || !image.naturalWidth) return;
      for (const link of document.querySelectorAll("#fallback, #unfolded-solution a:not([download])")) {
        link.href = image.currentSrc;
      }
    }
    image.addEventListener("load", loaded, {once: true});
    if (image.complete) loaded();
  }
  if (diagram) {
    linkFullSize(diagram);
    // A reader may print from the top before scrolling to the lazy image.
    addEventListener("beforeprint", () => { diagram.querySelector("img").loading = "eager"; });
  }
  function showDiagram() {
    if (!diagram || viewer.classList.contains("ready") || fallback.querySelector("picture")) return;
    const copy = diagram.cloneNode(true);
    fallback.prepend(copy);
    linkFullSize(copy);
  }
  showDiagram();
  document.getElementById("surface").addEventListener("contextlost", showDiagram);

  const contents = [...document.querySelectorAll(".contents ol a")];
  const sections = contents.map(a => document.getElementById(a.hash.slice(1)));
  function indicate(links, active) {
    for (const a of links) {
      if (a === active) a.setAttribute("aria-current", "location");
      else a.removeAttribute("aria-current");
    }
  }
  let previous = -2;
  function markChapter() {
    const threshold = window.innerHeight * .24;
    let current = -1;
    for (const [i, section] of sections.entries()) {
      if (section.getBoundingClientRect().top <= threshold) current = i;
    }
    if (window.innerHeight + scrollY >= document.documentElement.scrollHeight - 2) current = sections.length-1;
    if (current === previous) return;
    previous = current;
    indicate(contents, contents[current]);
  }
  addEventListener("scroll", markChapter, {passive: true});
  addEventListener("resize", markChapter);
  markChapter();
})();
