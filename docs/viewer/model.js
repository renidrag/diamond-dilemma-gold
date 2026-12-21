// A line is a connected component of printed segments. A group instead
// connects whole tiles, but only when a mark actually traverses their seam.
"use strict";

globalThis.GoldModel = (() => {
  const {cells, widths, rotations, pairs, slots, faces} = GOLD_DATA;

  function parse(text) {
    const rows = text.split(/\r?\n/).map(s => s.trim()).filter(Boolean);
    if (rows[0] === "=== GOLD BOARD ===") rows.shift();
    const placements = [];
    const labels = new Set();
    for (let facet = 0; facet < faces.length; ++facet) {
      if (rows.shift() !== `Facet ${facet}`) {
        throw new Error(`Expected Facet ${facet}. Open a Gold board with all ten facets in order.`);
      }
      for (const [row, width] of widths.entries()) {
        const values = rows.shift()?.split(/\s+/);
        if (values?.length !== width) {
          throw new Error(`Facet ${facet}, row ${row} needs ${width} entries.`);
        }
        for (const value of values) {
          if ([".", "..", "-"].includes(value)) {
            placements.push(null);
            continue;
          }
          const match = /^(\d+)@([0-5])$/.exec(value);
          if (!match || !pairs[+match[1]]) {
            throw new Error(`Invalid tile in facet ${facet}, row ${row}. Expected label@orientation or a dot.`);
          }
          const label = +match[1], rotation = +match[2];
          if (labels.has(label)) throw new Error(`Tile ${label} occurs more than once.`);
          const cell = cells[placements.length];
          if (rotation % 2 !== cell.parity) {
            throw new Error(`Tile ${label} has an invalid orientation for ${cell.face} at row ${row}, column ${cell.col}. Use a front-facing v2 board.`);
          }
          labels.add(label);
          const colour = label <= 32 ? "silver" : label <= 80 ? "red" : "blue";
          placements.push({label, rotation, colour});
        }
      }
    }
    if (rows.length) throw new Error("Unexpected content after the last facet.");
    return placements;
  }

  // The same mapping places the printed curves and the numbered face.
  function catalogueEdge(cell, rotation, side) {
    return cell.sides.indexOf(rotations[rotation].indexOf(side));
  }

  // Both sides of a seam must identify the same physical port. The builder's
  // polygon edges are clockwise, so their directions oppose across each join.
  function port(cell, rotation, slot) {
    const edge = catalogueEdge(cell, rotation, Math.floor(slot / slots));
    const a = cell.vertices[edge], b = cell.vertices[(edge + 1) % 3];
    const offset = slot % slots;
    const u = Math.min(a, b), v = Math.max(a, b);
    return {
      edge, slot, t: (offset + 0.5) / slots,
      seam: `${u}/${v}`,
      key: `${u}/${v}/${a < b ? offset : slots - 1 - offset}`,
    };
  }

  function largestGroup(neighbors) {
    const seen = new Set();
    let largest = 0;
    for (const i of neighbors.keys()) {
      if (seen.has(i)) continue;
      const group = new Set([i]);
      for (const j of group) {
        seen.add(j);
        for (const k of neighbors.get(j)) group.add(k);
      }
      largest = Math.max(largest, group.size);
    }
    return largest;
  }

  // Follow the published tour from A3 on piece 1. The entry only fixes
  // the starting point and direction of an already connected loop.
  function traceLine(line, ports, placements) {
    const first = line.segments.find(s => placements[s.cell].label === 1 &&
      s.ends.some(p => p.slot === 2));
    let entry = line.ends[0]?.port ?? first?.ends.find(p => p.slot === 2) ?? line.segments[0].ends[0];
    let segment = ports.get(entry.key).find(s => s.ends.includes(entry));
    const steps = [];
    for (let i=0; i<line.segments.length; ++i) {
      const exit = segment.ends.find(p => p !== entry);
      steps.push({segment, entry, exit});
      const next = ports.get(exit.key).find(s => s !== segment);
      if (!next) break;
      segment = next;
      entry = segment.ends.find(p => p.key === exit.key);
    }
    return steps;
  }

  function read(text) {
    const placements = parse(text);
    const segments = [], ports = new Map(), neighbors = new Map(), seams = new Map();
    for (const [i, tile] of placements.entries()) {
      if (!tile) continue;
      const cell = cells[i];
      neighbors.set(i, new Set());
      for (let j = 0; j < 3; ++j) {
        const a = cell.vertices[j], b = cell.vertices[(j + 1) % 3];
        const key = `${Math.min(a,b)}/${Math.max(a,b)}`;
        seams.set(key, (seams.get(key) || 0) + 1);
      }
      for (const pair of pairs[tile.label]) {
        const ends = pair.map(slot => port(cell, tile.rotation, slot));
        const segment = {cell: i, ends, line: null};
        segments.push(segment);
        for (const end of ends) {
          if (!ports.has(end.key)) ports.set(end.key, []);
          ports.get(end.key).push(segment);
        }
      }
    }

    const lines = [];
    for (const start of segments) {
      if (start.line) continue;
      const line = {cells: new Set(), segments: [], ends: [], joins: []};
      lines.push(line);
      const component = new Set([start]);
      for (const segment of component) {
        const i = segment.cell;
        segment.line = line;
        line.cells.add(i);
        line.segments.push(segment);
        for (const end of segment.ends) {
          const peer = ports.get(end.key).find(other => other !== segment);
          if (peer) {
            component.add(peer);
            neighbors.get(i).add(peer.cell);
            // Keep each matched pair of slots across a facet boundary once.
            // A single pair of tiles can carry several different crossings.
            if (i < peer.cell && cells[i].face !== cells[peer.cell].face) {
              const port = peer.ends.find(p => p.key === end.key);
              line.joins.push([{cell:i, port:end}, {cell:peer.cell, port}]);
            }
          } else {
            if (seams.get(end.seam) === 2) {
              throw new Error(`A mark on tile ${placements[i].label} meets a blank slot. Check the board and Gold catalogue.`);
            }
            line.ends.push({cell: i, port: end});
          }
        }
      }
      line.trace = traceLine(line, ports, placements);
    }
    lines.sort((a, b) => b.cells.size - a.cells.size || b.segments.length - a.segments.length);
    const open = lines.filter(line => line.ends.length === 2).length;
    return {placements, segments, lines, open, placed: neighbors.size, group: largestGroup(neighbors)};
  }

  return {read, port, catalogueEdge};
})();
