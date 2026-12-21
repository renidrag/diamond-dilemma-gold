// Rigid unfolding of the two pentagonal cones. Coordinates stay in the
// physical model's outside order [first rim corner, second rim corner, pole].
"use strict";

globalThis.GoldFold = (() => {
  const {points, faces} = GOLD_DATA;
  const add = (a, b) => a.map((v, i) => v + b[i]);
  const sub = (a, b) => a.map((v, i) => v - b[i]);
  const mul = (a, k) => a.map(v => v * k);
  const mix = (a, b, t) => add(mul(a, 1-t), mul(b, t));
  const dot = (a, b) => a.reduce((s, v, i) => s + v * b[i], 0);
  const unit = a => mul(a, 1 / Math.hypot(...a));
  const cross = ([x,y,z], [u,v,w]) => [y*w-z*v, z*u-x*w, x*v-y*u];

  function rotate(v, axis, angle) {
    const c = Math.cos(angle), s = Math.sin(angle);
    return add(add(mul(v, c), mul(cross(axis, v), s)), mul(axis, dot(axis, v)*(1-c)));
  }

  function frame([a,b,c]) {
    const x = unit(sub(b,a)), y = unit(sub(mix(a,b,.5),c));
    return {origin:a, x, y, normal:cross(y,x)};
  }

  const closed = faces.map(ids => ids.map(i => points[i]));
  const original = closed.map(frame);
  const rim = mix(closed[4][0], closed[4][1], .5);
  const angle = (a,b) => Math.acos(Math.max(-1,Math.min(1,dot(original[a].normal,original[b].normal))));
  const halfBend = angle(4,9)/2;

  // Hinge U4 to L4. Cut at U0–U1 and L1–L2.
  const wings = [[4,0],[4,3],[3,2],[2,1],[9,8],[8,7],[9,5],[5,6]].map(([parent,child]) => ({
    parent, child, bend:angle(parent,child),
    shared:faces[child].map(id => faces[parent].indexOf(id)),
    opposite:faces[parent].findIndex(id => !faces[child].includes(id)),
  }));

  function layout(amount) {
    if (amount === 0) return closed;
    const pose = [];
    for (const i of [4,9]) {
      const [a,b,c] = closed[i];
      const pole = add(rim, rotate(sub(c,rim), original[i].x, halfBend*amount));
      pose[i] = [a,b,pole];
    }
    for (const {parent,child,bend,shared,opposite} of wings) {
      const triangle = pose[parent];
      const [a,b] = shared.filter(k => k !== -1).map(k => triangle[k]);
      const mid = mix(a,b,.5);
      // In the flat net the third corner lies directly across the hinge.
      // Rotate that offset behind the parent by the remaining fold angle.
      const flat = sub(mid,triangle[opposite]);
      const back = mul(frame(triangle).normal, -Math.hypot(...flat));
      const theta = bend*(1-amount);
      const tip = add(mid,add(mul(flat,Math.cos(theta)),mul(back,Math.sin(theta))));
      pose[child] = shared.map(k => k === -1 ? tip : triangle[k]);
    }
    // The centroid stays at the orbit centre while the rim moves outwards.
    const centre = mul(pose.flat().reduce(add),1/(3*pose.length));
    return pose.map(triangle => triangle.map(p => rotate(sub(p,centre), [0,0,1], amount*2*Math.PI/5)));
  }

  // Classify a shared edge once in the open net. If both corners still
  // coincide it is a hinge. One shared corner leaves a clear wedge for a
  // dashed link. With neither corner shared, the link would cross tiles.
  const flat = layout(1);
  function splitCorners(i,j) {
    let count = 0;
    for (const [k,id] of faces[i].entries()) {
      const m = faces[j].indexOf(id);
      if (m >= 0 && Math.hypot(...sub(flat[i][k],flat[j][m])) > 1e-9) ++count;
    }
    return count;
  }

  return {layout, frame, splitCorners, add, sub, mul, mix, dot, unit, cross, rotate};
})();
