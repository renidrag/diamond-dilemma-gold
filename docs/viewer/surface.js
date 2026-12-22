// Orthographic renderer for the hinged Gold surface. The camera rotates
// in 3D. Each front-facing facet is a plane, so a single affine transform
// projects every detail on it, including the Bézier curves, without distortion.
"use strict";

globalThis.GoldSurface = (() => {
  const {points, faces, cells} = GOLD_DATA;
  const {add, sub, mul, mix, dot, unit, cross} = GoldFold;
  const transform = (camera, p) => camera.map(axis => dot(axis, p));
  const up = [0, 0, 1];

  function polygon(v) {
    const path = new Path2D();
    path.moveTo(...v[0]);
    for (let j=1; j<v.length; ++j) path.lineTo(...v[j]);
    path.closePath();
    return path;
  }

  // Facet-local drawing units: a small triangle has a side of 100.
  const U = 400;
  const closed = GoldFold.layout(0);
  const assembled = closed.map(GoldFold.frame);
  const facets = closed.map((triangle, index) => {
    const {origin,x,y} = assembled[index];
    const local = p => [dot(sub(p, origin), x)*U, dot(sub(p, origin), y)*U];
    return {index, local, path:polygon(triangle.map(local)), tiles:[]};
  });
  const tiles = cells.map((cell, i) => {
    const face = facets[Math.floor(i / 16)];
    const v = cell.vertices.map(j => face.local(points[j]));
    const centre = mul(v.reduce(add), 1/3);
    const inward = v.map((a, j) => unit(sub(centre, mix(a, v[(j+1)%3], .5))));
    const tile = {i, face, v, centre, inward, path:polygon(v)};
    face.tiles.push(tile);
    return tile;
  });

  function edgePoint(v, {edge, t}) {
    return mix(v[edge], v[(edge+1)%3], t);
  }

  function tracePaths(segments) {
    // Use the shorter clockwise interval on the three-sided perimeter.
    // A pair inside another interval needs its own track nearer the edge.
    const span = (a,b) => (b.edge + b.t - a.edge - a.t + 3) % 3;
    const groups = new Map();
    for (const segment of segments) {
      let [a,b] = segment.ends;
      if (span(a,b) > 1.5) [a,b] = [b,a];
      if (!groups.has(segment.cell)) groups.set(segment.cell, []);
      groups.get(segment.cell).push({segment, a, b});
    }
    const paths = new Map();
    for (const [cell, pairs] of groups) {
      for (const {segment,a,b} of pairs) {
        const nested = pairs.some(p => span(p.a,a) + span(a,b) < span(p.a,p.b));
        paths.set(segment, curve(tiles[cell], [a,b], nested));
      }
    }
    return paths;
  }

  function curve({v, centre, inward}, ends, nested) {
    const [a,b] = ends.map(e => edgePoint(v,e));
    // In a 100-unit equilateral triangle the centre is 28.87 units from
    // each side. Enter normally, keeping the controls outside the number.
    const radius = nested ? 25 : 19.5;
    const depth = Math.min(28.5-radius, .45*Math.hypot(...sub(a,b)));
    const controls = ends.map(({edge,t}, i) => {
      const distance = Math.min(depth, Math.min(t,1-t)*145);
      return add(i ? b : a, mul(inward[edge], distance));
    });
    // Join the two tangents with a circular arc only where the direct
    // curve would run through the space reserved for the label.
    const [start,end] = controls.map(p => {
      const [x,y] = sub(p,centre);
      return {angle:Math.atan2(y,x), offset:Math.acos(radius/Math.hypot(x,y))};
    });
    const sweep = (end.angle - start.angle + 2*Math.PI) % (2*Math.PI);
    const path = new Path2D();
    path.moveTo(...a);
    if (sweep <= start.offset + end.offset) {
      path.bezierCurveTo(...controls[0], ...controls[1], ...b);
    } else {
      const angle = start.angle + start.offset;
      const finish = start.angle + sweep - end.offset;
      const circle = u => add(centre,mul([Math.cos(u),Math.sin(u)],radius));
      const tangent = circle(angle), other = circle(finish);
      path.quadraticCurveTo(...controls[0], ...tangent);
      path.arc(...centre, radius, angle, finish);
      path.quadraticCurveTo(...controls[1], ...b);
    }
    return path;
  }

  function stroke(ctx, path, width, colour) {
    ctx.lineWidth = width;
    ctx.strokeStyle = colour;
    ctx.stroke(path);
  }

  function cutLinks(line) {
    const gaps = new Map(), pairs = [];
    for (const ends of line?.joins || []) {
      const [a,b] = ends.map(end => tiles[end.cell].face.index);
      const split = GoldFold.splitCorners(a,b);
      if (split === 1) {
        const gap = a + "/" + b;
        if (!gaps.has(gap)) gaps.set(gap,[]);
        gaps.get(gap).push(ends);
      }
      if (split === 2) pairs.push(ends);
    }
    // Assign letters in order along the upper rim, independent of the view.
    function rimPosition([{cell,port}]) {
      const tile = tiles[cell];
      return tile.face.index*U + edgePoint(tile.v,port)[0];
    }
    pairs.sort((a,b) => rimPosition(a)-rimPosition(b));
    return {gaps,pairs};
  }

  // The spans across one wedge are parallel. Fan out crowded dashes in
  // the gap, keeping both ends on the exact printed slots.
  function drawGap(ctx, links, screen, gold, width) {
    const spans = [];
    for (const ends of links) {
      const [a,b] = ends.map(screen);
      if (!a || !b) return;
      const length = Math.hypot(...sub(a,b));
      if (length > .5) spans.push({a,b,length,mid:mix(a,b,.5)});
    }
    if (!spans.length) return;
    spans.sort((a,b) => a.length-b.length);
    const outer = spans.at(-1);
    const [dx,dy] = unit(sub(outer.b,outer.a));
    let out = [-dy,dx];
    if (dot(out,sub(outer.mid,spans[0].mid)) < 0) out = mul(out,-1);
    ctx.save();
    ctx.lineCap = "round";
    let last = -Infinity;
    for (const {a,b,length,mid} of spans) {
      const position = dot(mid,out);
      const lift = Math.min(length*.12,Math.max(0,last+width+2.8-position));
      last = position+lift;
      const spacing = length / Math.max(1,Math.round(length/(width*5.8)));
      ctx.setLineDash([spacing*.50,spacing*.50]);
      ctx.lineDashOffset = spacing*.25;
      const path = new Path2D();
      path.moveTo(...a);
      if (lift) path.quadraticCurveTo(...add(mid,mul(out,2*lift)),...b);
      else path.lineTo(...b);
      stroke(ctx,path,width+1.1,"#81530b");
      stroke(ctx,path,width,gold);
    }
    ctx.restore();
  }

  // Retain the C, D and E matching labels used in the solution diagram.
  function pairLetter(index) {
    let n = index+3, label = "";
    while (n > 0) {
      label = String.fromCharCode(65+(n-1)%26) + label;
      n = Math.floor((n-1)/26);
    }
    return label;
  }

  function drawPairs(ctx, pairs, screen, visible, gold, radius) {
    const rows = new Map();
    for (const [i,ends] of pairs.entries()) {
      const points = ends.map(screen);
      if (points.includes(null)) continue;
      for (const [j,{cell}] of ends.entries()) {
        const face = tiles[cell].face;
        if (!rows.has(face)) rows.set(face,[]);
        rows.get(face).push({p:points[j],label:pairLetter(i)});
      }
    }

    ctx.save();
    for (const [face,row] of rows) {
      // These cuts follow the equatorial edge (the local x axis). Space
      // neighbouring badges along it, keeping their leaders in slot order.
      const {a,b} = visible.get(face).matrix;
      const along = unit([a,b]), out = [-along[1],along[0]];
      row.sort((u,v) => dot(sub(u.p,v.p),along));
      const gap = radius*2+3;
      let last = -Infinity;
      for (const item of row) {
        item.t = dot(item.p,along);
        last = item.forward = Math.max(item.t,last+gap);
      }
      last = Infinity;
      for (const item of row.reverse()) {
        last = Math.min(item.t,last-gap);
        const shift = (item.forward+last)/2 - item.t;
        item.centre = add(item.p,add(mul(out,radius+9),mul(along,shift)));
        const path = new Path2D();
        path.moveTo(...item.p);
        path.lineTo(...item.centre);
        stroke(ctx,path,2.7,"#92630b");
        stroke(ctx,path,1.6,gold);
      }
      for (const {centre,label} of row) {
        ctx.beginPath();
        ctx.arc(...centre,radius,0,2*Math.PI);
        ctx.fillStyle = gold;
        ctx.fill();
        ctx.strokeStyle = "#855800";
        ctx.lineWidth = 1;
        ctx.stroke();
        ctx.fillStyle = "#362505";
        ctx.font = `bold ${Math.round(radius*(label.length > 1 ? .94 : 1.32))}px Arial, sans-serif`;
        ctx.fillText(label,...centre);
      }
    }
    ctx.restore();
  }

  // Light the printed lines, tile numbers and enamel together. Shading is
  // determined by the physical face normal, so the unfolded net is evenly lit.
  function drawDiagram(ctx, frames, board, selected, ink, scale, colours, labels, amount) {
    const seams = new Path2D(), occupied = new Path2D(), picked = new Path2D();
    const outlines = [];
    ctx.lineCap = ctx.lineJoin = "round";
    const fine = Math.min(2,Math.max(.62,scale*.0027));
    for (const {face, matrix, normal} of frames) {
      const outline = new Path2D();
      outline.addPath(face.path,matrix);
      seams.addPath(outline);
      outlines.push({outline,normal});
      ctx.fillStyle = "#172231";
      ctx.fill(outline);
      for (const tile of face.tiles) {
        const path = new Path2D();
        path.addPath(tile.path,matrix);
        ctx.fillStyle = colours[board.placements[tile.i].colour];
        ctx.fill(path);
        occupied.addPath(path);
        if (selected === tile.i) picked.addPath(path);
      }
    }
    ctx.save();
    ctx.translate(.55*fine,.95*fine);
    stroke(ctx,occupied,fine*1.55,"rgba(255,252,224,.43)");
    ctx.restore();
    stroke(ctx,occupied,fine*1.6,"rgba(15,19,28,.87)");
    stroke(ctx,seams,fine*2.1,"#101e2a");

    const weight = Math.min(18,Math.max(1.55,scale*.0106));
    const paths = [];
    const width = ctx.canvas.clientWidth;
    const foil = ctx.createLinearGradient(0,0,width,width*.37);
    for (const [t,c] of [[0,"#d8993e"],[.23,"#ffe196"],[.38,"#ffc655"],[.53,"#fff0b2"],
                        [.6,colours.gold],[.76,"#ffda7d"],[.95,"#e6a741"],[1,"#f6c16c"]]) {
      foil.addColorStop(t,c);
    }
    for (const {face,matrix,normal} of frames) {
      const path = new Path2D();
      path.addPath(ink.get(face),matrix);
      const thickness = weight * Math.min(1,.41 + normal[2]);
      stroke(ctx,path,thickness+fine*1.35,"rgba(46,24,3,.92)");
      paths.push({path,thickness});
    }
    for (const {path,thickness} of paths) {
      stroke(ctx,path,thickness,foil);
    }
    drawNumbers(ctx, frames, labels);
    if (amount < 1) {
      const sheen = ctx.createLinearGradient(width*.1,0,width*.88,width*.7);
      sheen.addColorStop(0, "rgba(255,250,233,.17)");
      sheen.addColorStop(.4,"rgba(255,250,233,.01)");
      sheen.addColorStop(.84,"rgba(0,19,43,.05)");
      sheen.addColorStop(1,"rgba(0,19,43,0)");
      for (const {outline,normal:[x,y,z]} of outlines) {
        const light = .61*y - .71*x + .34*z;
        const shade = Math.min(.42, Math.max(0,.221 - .295*light));
        ctx.globalAlpha = 1-amount;
        ctx.fillStyle = "rgba(5,14,29,"+shade+")";
        ctx.fill(outline);
        ctx.fillStyle = sheen;
        ctx.fill(outline);
        if (light > .69) {
          ctx.fillStyle = "rgba(255,248,213," + (.25*(light-.69)) + ")";
          ctx.fill(outline);
        }
      }
      ctx.globalAlpha = 1;
    }
    if (selected !== null) {
      ctx.fillStyle = "rgba(255,239,166,.24)";
      ctx.fill(picked);
      stroke(ctx,picked,4*fine,"#162735");
      stroke(ctx,picked,2.55*fine,"#fffade");
    }
  }

  const numberFont = "bold 16px Arial, sans-serif";

  function numberLayout(ctx, placements) {
    ctx.save();
    ctx.font = numberFont;
    ctx.textAlign = "center";
    ctx.textBaseline = "alphabetic";
    const labels = placements.map((placed, i) => {
      if (!placed) return null;
      // Catalogue side A runs from bottom right to bottom left. Its inward
      // normal points to the top of the digits in the facet's y-down plane.
      const base = GoldModel.catalogueEdge(cells[i], placed.rotation, 0);
      const [nx,ny] = tiles[i].inward[base];
      const transform = [-ny,nx,-nx,-ny,...tiles[i].centre];
      const text = String(placed.label);
      const metrics = ctx.measureText(text);
      const x = (metrics.actualBoundingBoxLeft - metrics.actualBoundingBoxRight)/2;
      const y = (metrics.actualBoundingBoxAscent - metrics.actualBoundingBoxDescent)/2;
      const colour = placed.colour === "silver" ? "#101825" : "#fffdf7";
      return {text, colour, transform, x, y, underline:y+metrics.actualBoundingBoxDescent+2.5,
        halfWidth:metrics.width/2};
    });
    ctx.restore();
    return labels;
  }

  function drawNumbers(ctx, frames, labels) {
    ctx.save();
    ctx.font = numberFont;
    ctx.textBaseline = "alphabetic";
    ctx.lineWidth = 1.7;
    ctx.lineCap = "butt";
    for (const {face, matrix} of frames) {
      ctx.save();
      ctx.transform(matrix.a,matrix.b,matrix.c,matrix.d,matrix.e,matrix.f);
      for (const tile of face.tiles) {
        const label = labels[tile.i];
        if (!label) continue;
        const {text, transform, x, y, underline, halfWidth} = label;
        ctx.save();
        ctx.transform(...transform);
        ctx.fillStyle = ctx.strokeStyle = label.colour;
        ctx.fillText(text,x,y);
        ctx.beginPath();
        ctx.moveTo(-halfWidth,underline);
        ctx.lineTo(halfWidth,underline);
        ctx.stroke();
        ctx.restore();
      }
      ctx.restore();
    }
    ctx.restore();
  }

  // Angles are relative to the U0/L0 equatorial edge, with world Z up.
  const right0 = assembled[0].x, front0 = cross(right0, up);
  const radius = Math.hypot(...points[faces[0][0]]);
  const halfHeight = points[faces[0][2]][2];
  const rad = Math.PI/180;
  const wrap = angle => (angle + 540)%360 - 180;
  const blend = (a,b,angle) => add(mul(a,Math.cos(angle)),mul(b,Math.sin(angle)));

  function basis(yaw, tilt) {
    const right = blend(right0, front0, yaw);
    const front = blend(front0, right0, -yaw);
    return [right, blend(up, front, -tilt), blend(front, up, tilt)];
  }

  function create(canvas, board, home) {
    const ctx = canvas.getContext("2d");
    const style = getComputedStyle(canvas);
    const colours = Object.fromEntries(["silver", "red", "blue", "gold"]
      .map(name => [name,style.getPropertyValue("--"+name).trim()]));
    let camera, angles, frames, scale, centre, zoom = 1;
    const labels = numberLayout(ctx,board.placements);
    const links = cutLinks(board.lines[0]);
    const ink = new Map(facets.map(face => [face,new Path2D()]));
    for (const [segment, path] of tracePaths(board.segments)) {
      ink.get(tiles[segment.cell].face).addPath(path);
    }
    let amount = 0, pose = closed, geometry = assembled;
    let focus = [0,0,0];

    function setAngles({yaw, tilt, roll}) {
      angles = {yaw, tilt, roll};
      const [x,y,z] = basis(yaw*rad, tilt*rad);
      camera = [blend(x,y,roll*rad), blend(y,x,-roll*rad), z];
    }

    setAngles(home);

    // The net and the solid share the same ten hinged faces. Blend from
    // the current camera to either the face-on net or the home position.
    // The same unfolding fits a tall phone screen better turned through 90°.
    function netPose() {
      return {yaw:0,tilt:0,roll:canvas.clientHeight > canvas.clientWidth*1.08 ? 0 : -90};
    }

    function unfold(next, from) {
      amount = next;
      pose = GoldFold.layout(amount);
      geometry = pose.map(GoldFold.frame);
      const t = from ? next : 1-next;
      const start = from || netPose();
      const target = from ? netPose() : home;
      setAngles({yaw:wrap(start.yaw+t*wrap(target.yaw-start.yaw)),
        tilt:start.tilt*(1-t)+target.tilt*t,roll:wrap(start.roll+t*wrap(target.roll-start.roll))});
      focus = [0,0,0];
    }

    function pan(dx,dy) {
      // Constrain the pan centre to the projected bounds of the net.
      function shift(axis, delta) {
        const positions = pose.flat().map(p => dot(p,axis));
        const next = dot(focus,axis) + delta/scale;
        return mul(axis,Math.max(Math.min(...positions),Math.min(Math.max(...positions),next)));
      }
      focus = add(shift(camera[0],-dx),shift(camera[1],dy));
    }

    // Compose camera-space rotations, with no pole clamps or Euler singularity.
    function turn(dx,dy) {
      const [x,y,z] = camera;
      const right = add(mul(x,Math.cos(dx)),mul(z,Math.sin(dx)));
      const front = add(mul(z,Math.cos(dx)),mul(x,-Math.sin(dx)));
      const top = sub(mul(y,Math.cos(dy)),mul(front,Math.sin(dy)));
      const zAxis = unit(cross(right,top));
      camera = [unit(right),unit(cross(zAxis,right)),zAxis];
      const frontAxis = camera[2];
      const yaw = Math.atan2(-dot(frontAxis,right0),dot(frontAxis,front0));
      const tilt = Math.atan2(frontAxis[2],Math.hypot(frontAxis[0],frontAxis[1]));
      const [a,b] = basis(yaw,tilt);
      angles = {yaw:yaw/rad,tilt:tilt/rad,roll:Math.atan2(dot(right,b),dot(right,a))/rad};
    }

    function onSurface(tile, [u,v], planes = geometry) {
      const {origin,x,y} = planes[tile.face.index];
      return add(origin,add(mul(x,u/U),mul(y,v/U)));
    }

    function endPosition({cell, port}) {
      const tile = tiles[cell];
      return onSurface(tile,edgePoint(tile.v,port));
    }

    // Bring a requested piece into view without changing the puzzle or its scale.
    function reveal(cell) {
      const tile = tiles[cell];
      const point = onSurface(tile, tile.centre);
      if (amount === 1) {
        if (zoom > 1) focus = point;
      } else {
        const axis = unit(point);
        const yaw = Math.atan2(-dot(axis,right0),dot(axis,front0));
        const tilt = Math.asin(axis[2]);
        // Keep the piece number upright. Side A runs from right to left.
        const base = GoldModel.catalogueEdge(cells[cell],board.placements[cell].rotation,0);
        const corners = cells[cell].vertices;
        const right = sub(points[corners[base]],points[corners[(base+1)%3]]);
        const [x,y] = basis(yaw,tilt);
        const roll = Math.atan2(dot(right,y),dot(right,x));
        setAngles({yaw:yaw/rad, tilt:tilt/rad, roll:roll/rad});
      }
    }

    // A cut in the unfolded net can leave the centre of the canvas empty.
    function centreCell() {
      const direct = hit(...centre);
      if (direct !== null) return direct;
      let cell = null, distance = Infinity;
      for (const {face} of frames) {
        for (const tile of face.tiles) {
          const p = project(onSurface(tile, tile.centre));
          const d = Math.hypot(...sub(p,centre));
          if (d < distance) {
            cell = tile.i;
            distance = d;
          }
        }
      }
      return cell;
    }

    function zoomTo(value) {
      if (value <= 1) focus = [0,0,0];
      zoom = value;
    }

    function project(p) {
      const d = sub(p,focus);
      return [centre[0]+dot(camera[0],d)*scale, centre[1]-dot(camera[1],d)*scale];
    }

    function draw(selected) {
      const width = canvas.clientWidth, height = canvas.clientHeight;
      // Supersample thin edges on standard displays, but cap the backing
      // buffer on large monitors to keep rotation smooth.
      const dpr = Math.min(Math.max(window.devicePixelRatio || 1,2),3,Math.sqrt(8000000/(width*height)));
      const w = Math.round(width*dpr), h = Math.round(height*dpr);
      if (canvas.width !== w || canvas.height !== h) {
        canvas.width = w;
        canvas.height = h;
      }
      if (!w || !h) return;
      if (amount === 1) setAngles(netPose());
      ctx.setTransform(dpr,0,0,dpr,0,0);
      ctx.clearRect(0,0,width,height);

      // Keep the closed rim's full sweep in frame. As the wings open, fit
      // the projected corners, keeping the front view as a lower bound on
      // the space they need so an edge-on net doesn't suddenly zoom in.
      centre = [width*.5, height*.5];
      function extent(axis) {
        const horizontal = Math.hypot(axis[0],axis[1]);
        const front = add(mul(right0,horizontal),mul(up,axis[2]));
        return Math.max(radius*horizontal,...pose.flat().map(p =>
          Math.max(Math.abs(dot(p,axis)),Math.abs(dot(p,front)))));
      }
      const showLinks = amount > 0;
      // Reserve room for the paired letters at the edge of the open net.
      const pad = links.pairs.length ? 28 * Math.min(1,amount*3) : 0;
      const size = Math.min((width/2-Math.max(14,pad))/Math.max(radius,extent(camera[0])),
        (height/2-Math.max(19,pad))/Math.max(halfHeight,extent(camera[1])));
      scale = Math.max(1, size)*zoom;

      frames = [];
      const backs = new Path2D();
      for (const face of facets) {
        const plane = geometry[face.index];
        const normal = transform(camera, plane.normal);
        const x = transform(camera, plane.x), y = transform(camera, plane.y);
        const [a,b] = project(plane.origin);
        const k = scale/U;
        const matrix = new DOMMatrix([k*x[0],-k*x[1],k*y[0],-k*y[1],a,b]);
        if (normal[2] > .0001) frames.push({face, normal, matrix});
        else if (amount) backs.addPath(face.path,matrix);
      }
      // All ten triangles stay on the convex hull throughout this unfolding.
      // Paint the exposed backs first, with no mirrored print or hit targets.
      if (amount) {
        ctx.fillStyle = "#e1e7ee";
        ctx.fill(backs);
        stroke(ctx,backs,1,"#9daebd");
      }
      const visible = new Map(frames.map(frame => [frame.face,frame]));
      const screen = end => visible.has(tiles[end.cell].face) ? project(endPosition(end)) : null;
      if (showLinks) {
        // Paint underneath the printed faces, including at oblique angles.
        for (const gap of links.gaps.values()) {
          drawGap(ctx,gap,screen,colours.gold,Math.min(3.5,Math.max(1.6,scale*.011)));
        }
      }
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      drawDiagram(ctx,frames,board,selected,ink,scale,colours,labels,amount);
      if (showLinks) {
        drawPairs(ctx,links.pairs,screen,visible,colours.gold,Math.min(11,Math.max(8,scale*.036)));
      }
    }

    function hit(x,y) {
      for (const frame of frames) {
        const p = new DOMPoint(x,y).matrixTransform(frame.matrix.inverse());
        for (const {v,i} of frame.face.tiles) {
          // Include the seam itself despite rounding in the inverse matrix.
          // Vertices are clockwise, in facet-local (y down) coordinates.
          if (v.every(([a,b],j) => {
            const [c,d] = v[(j+1)%3];
            return (c-a)*(p.y-b) >= (d-b)*(p.x-a) - 1e-5;
          })) return i;
        }
      }
      return null;
    }

    return {draw, hit, turn, unfold, pan, reveal, centreCell, getAngles: () => angles, zoom: zoomTo};
  }

  return {create};
})();
