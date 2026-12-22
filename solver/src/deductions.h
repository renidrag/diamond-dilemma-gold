#include "bridges.h"
#include <inttypes.h>
#include <limits.h>
typedef struct dd_gold_deductions dd_gold_deductions;
/* Catalogue-specific transitions and a stateless test on a complete snapshot.
 * Count printed segments reached starting at each exposed port. Every open
 * path contributes twice its length. No port on a cycle is reachable.
 * Only use on edge-compatible partial boards with unique tile labels. */
typedef struct {
    uint8_t count, ends[2 * DD_TILE_MAX_SEGMENTS], exit[DD_TILE_SLOTS];
} route_tile;
typedef struct {
    uint8_t cell, entry;
} route_seam;
static route_tile routing[DD_SEARCH_MAX_LITERALS];
static route_seam seam[DD_GOLD_TILE_COUNT][DD_TILE_SLOTS];
static int printed_ends;
/* Candidate exclusions from complete return paths ending on ONE empty
 * cell. Each pose has at most three segments. A cycle alternates between
 * the fixed matching and the candidate matching. These arrays are local
 * to one snapshot, apart from the immutable catalogue bitsets. */
static uint64_t paired_slots[DD_TILE_SLOTS][DD_TILE_SLOTS][DD_SEARCH_MAX_LITERAL_WORDS];
typedef struct {
    uint8_t count[DD_GOLD_TILE_COUNT], cells[DD_GOLD_TILE_COUNT];
    uint8_t ends[DD_GOLD_TILE_COUNT][2 * DD_TILE_MAX_SEGMENTS];
    int n;
} local_pairs;
static void add_return(local_pairs *p, int cell, int a, int b)
{
    int k = p->count[cell]++;
    if (k == 0) p->cells[p->n++] = cell;
    /* More than six demanded slots also proves that no pose fits. */
    if (k >= DD_TILE_MAX_SEGMENTS) return;
    p->ends[cell][2 * k] = a;
    p->ends[cell][2 * k + 1] = b;
}
static bool remove_closures(const local_pairs *p, uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS],
                            int *counts)
{
    for (int i = 0; i < p->n; ++i) {
        int x = p->cells[i];
        /* Three returns saturate all six possible tile ends. Every fitting
         * pose closes at least one circuit. Leave final closure to validator. */
        if (p->count[x] >= 3) return false;
        const uint8_t *e = p->ends[x];
        int a = e[0], b = e[1];
        for (int w = 0; w < DD_SEARCH_MAX_LITERAL_WORDS; ++w) {
            if (!domains[x][w]) continue;
            uint64_t bad = paired_slots[a][b][w];
            if (p->count[x] == 2) {
                int c = e[2], d = e[3];
                bad |= paired_slots[c][d][w];
                bad |= paired_slots[a][c][w] & paired_slots[b][d][w];
                bad |= paired_slots[a][d][w] & paired_slots[b][c][w];
            }
            uint64_t drop = domains[x][w] & bad;
            if (drop) {
                domains[x][w] ^= drop;
                counts[x] -= __builtin_popcountll(drop);
                if (!counts[x]) return false;
            }
        }
    }
    return true;
}
/* Stateless contraction of the fixed paths. At an empty cell, a printed
 * port can meet either another empty cell directly or the end of a path
 * through fixed cells. The map on such ports is an involution.
 * A snapshot belongs to the enclosing filter call, never a descendant. */
typedef struct {
    route_seam other[DD_GOLD_TILE_COUNT][DD_TILE_SLOTS];
    int outside;
} route_edges;
static bool patch_possible(const route_edges *paths, const int *cells, const int *poses, int n)
{
    /* Leave the final circuit to the full validator. */
    if (paths->outside <= 2 * DD_TILE_MAX_SEGMENTS * n) return true;
    uint8_t position[DD_GOLD_TILE_COUNT] = {0};
    for (int i = 0; i < n; ++i)
        position[cells[i]] = i + 1;
    for (int i = 0; i < n; ++i) {
        int x = cells[i];
        const route_tile *p = &routing[poses[i]];
        const route_seam *links = paths->other[x];
        /* Every circuit has a first cell in the patch order. Start at
         * each segment of that cell. Skip paths that leave the patch or
         * hit an earlier cell. A closed walk re-enters the first segment
         * at its other port. */
        for (int j = 0; j < p->count; j += 2) {
            int start = p->ends[j];
            route_seam t = links[start];
            if (position[t.cell] <= i || position[links[p->ends[j + 1]].cell] <= i) continue;
            do {
                int lit = poses[position[t.cell] - 1];
                int out = routing[lit].exit[t.entry];
                if (out == UINT8_MAX) abort();
                if (t.cell == x && out == start) return false;
                t = paths->other[t.cell][out];
            } while (position[t.cell] > i);
        }
    }
    return true;
}
static int local_port(int orientation, int canonical)
{
    int side = dd_tile_local_side_for_canonical(orientation, dd_tile_slot_side(canonical));
    return dd_tile_slot_index(side, dd_tile_slot_offset(canonical));
}
void init_routes(const dd_catalogue *cat)
{
    char error[256];
    if (cat->count != DD_GOLD_TILE_COUNT) abort();
    printed_ends = 0;
    memset(paired_slots, 0, sizeof(paired_slots));
    for (int i = 0; i < DD_GOLD_TILE_COUNT; ++i) {
        dd_tile t;
        if (!dd_tile_parse(&t, cat->entries[i].canonical, error, sizeof(error))) abort();
        printed_ends += 2 * t.segment_count;
        for (int o = 0; o < DD_TILE_ORIENTATIONS; ++o) {
            route_tile *p = &routing[i * DD_TILE_ORIENTATIONS + o];
            memset(p->exit, UINT8_MAX, sizeof(p->exit));
            p->count = 0;
            for (int j = 0; j < t.segment_count; ++j) {
                int a = local_port(o, t.segments[j].slot_a);
                int b = local_port(o, t.segments[j].slot_b);
                p->exit[a] = b;
                p->exit[b] = a;
                p->ends[p->count++] = a;
                p->ends[p->count++] = b;
                int lit = i * DD_TILE_ORIENTATIONS + o;
                paired_slots[a][b][lit / 64] |= UINT64_C(1) << (lit % 64);
                paired_slots[b][a][lit / 64] |= UINT64_C(1) << (lit % 64);
            }
        }
        int r, c;
        if (!dd_gold_row_col_from_index(i % 16, &r, &c)) abort();
        for (int side = 0; side < 3; ++side) {
            dd_gold_edge_mate mate;
            if (!dd_gold_edge_mate_for(i / 16, r, c, side, &mate) || mate.is_boundary) abort();
            int other =
                16 * mate.neighbor.facet + dd_gold_local_index(mate.neighbor.row, mate.neighbor.col);
            for (int k = 0; k < DD_SLOTS_PER_SIDE; ++k) {
                seam[i][dd_tile_slot_index(side, k)] = (route_seam){
                    other, dd_tile_slot_index(mate.neighbor_side, DD_SLOTS_PER_SIDE - 1 - k)};
            }
        }
    }
}
static bool return_filter(const int *assigned, uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS],
                          int *counts, route_edges *paths)
{
    local_pairs returns;
    memset(returns.count, 0, sizeof(returns.count));
    returns.n = 0;
    memcpy(paths->other, seam, sizeof(seam));
    int total = 0, walked = 0;
    for (int x = 0; x < DD_GOLD_TILE_COUNT; ++x) {
        if (assigned[x] < 0) continue;
        const route_tile *p = &routing[assigned[x]];
        total += p->count;
        for (int i = 0; i < p->count; ++i) {
            int a = p->ends[i];
            if (assigned[seam[x][a].cell] >= 0) continue;
            /* Initially this port leads straight to x. A replaced link
             * points to another empty port, so the opposite walk has
             * already counted this path and installed both directions. */
            route_seam first = seam[x][a];
            if (assigned[paths->other[first.cell][first.entry].cell] < 0) continue;
            int y = x, entry = a;
            while (assigned[y] >= 0) {
                const int out = routing[assigned[y]].exit[entry];
                if (out == UINT8_MAX || ++walked > printed_ends) abort();
                route_seam next = seam[y][out];
                y = next.cell;
                entry = next.entry;
            }
            route_seam start = seam[x][a];
            paths->other[start.cell][start.entry] = (route_seam){y, entry};
            paths->other[y][entry] = start;
            if (y == start.cell) add_return(&returns, y, start.entry, entry);
        }
    }
    walked *= 2;
    if (walked > total || (walked & 1)) abort();
    /* If all printed tiles are fixed the final validator decides. */
    if (walked < total && total < printed_ends) return false;
    paths->outside = printed_ends - total;
    if (total + 2 * DD_TILE_MAX_SEGMENTS >= printed_ends) return true;
    return remove_closures(&returns, domains, counts);
}
enum { SIDES = DD_BRIDGE_SIDES, CELLS = DD_GOLD_TILE_COUNT, WORDS = (CELLS + 63) / 64 };
typedef uint64_t labels[WORDS];
/* If X takes this literal, the adjacent Y must use a label from via[key].
 * Only ever read the placement at Y and the global supply of unused labels.
 * Do not propagate between two unassigned cells' candidate lists. */
typedef struct {
    uint8_t x, y;
    uint16_t literal;
    uint32_t key;
} requirement;
struct dd_gold_deductions {
    dd_gold_bridges *base;
    bool inventory;
    uint8_t neighbor[CELLS][3], back[CELLS][3], rotation[CELLS][3][3];
    uint8_t ring_cells[CELLS][4], ring_sides[CELLS][4];
    const dd_six_path *outside[CELLS][3];
    bool on_ring[CELLS];
    uint16_t degree[SIDES], mates[SIDES][SIDES];
    labels *via;
    unsigned long long removed, pruned;
    /* Requirements are appended once, when both endpoints become fixed.
     * The parent prefix is immutable. Siblings overwrite only its suffix. */
    int end[CELLS + 1];
    requirement *pending;
};
static int turn_side(int s, int t)
{
    return 3 * (s / 3) + (s + 1 + t) % 3;
}
static int via_index(int middle, int b, int ty)
{
    return (2 * middle + ty) * SIDES + b;
}
static bool map_neighbors(dd_gold_deductions *d)
{
    int parity[CELLS];
    for (int i = 0; i < CELLS; ++i) {
        int row, col;
        if (!dd_gold_row_col_from_index(i % DD_TILES_PER_FACET, &row, &col)) return false;
        parity[i] = dd_gold_required_parity(i / DD_TILES_PER_FACET, col);
        for (int s = 0; s < 3; ++s) {
            dd_gold_edge_mate m;
            if (!dd_gold_edge_mate_for(i / DD_TILES_PER_FACET, row, col, s, &m) || m.is_boundary)
                return false;
            d->neighbor[i][s] = m.neighbor.facet * DD_TILES_PER_FACET +
                                dd_gold_local_index(m.neighbor.row, m.neighbor.col);
            d->back[i][s] = m.neighbor_side;
            int required = dd_gold_required_parity(m.neighbor.facet, m.neighbor.col);
            for (int o = required; o < 6; o += 2)
                d->rotation[i][s][dd_tile_canonical_side(o, m.neighbor_side)] = o;
        }
    }
    if (!d->base->loops) return true;
    /* Walk the same physical +1 turn across facets. Each of the three
     * incoming sides at a cell selects a different vertex of its triangle. */
    dd_gold_short_loops *loops = d->base->loops;
    int starts = 0, six_starts = 0;
    if (loops->six_enabled) memset(loops->six_count, 0, sizeof(loops->six_count));
    for (int i = 0; i < CELLS; ++i) {
        for (int s = 0; s < 3; ++s) {
            int x = i, in = s;
            dd_six_path path;
            for (int j = 0; j < (loops->six_enabled ? 6 : 4); ++j) {
                path.cell[j] = x;
                path.in[j] = in;
                int face = dd_tile_canonical_side(parity[x], in);
                int out = dd_tile_local_side_for_canonical(parity[x], (face + 1) % 3);
                int external = 3 - in - out;
                path.leaf[j] = d->neighbor[x][external];
                path.leaf_in[j] = d->back[x][external];
                in = d->back[x][out];
                x = d->neighbor[x][out];
                if (x != i || in != s) continue;
                if (j == 3) {
                    if (d->on_ring[i]) return false;
                    d->on_ring[i] = true;
                    memcpy(d->ring_cells[i], path.cell, sizeof(d->ring_cells[i]));
                    memcpy(d->ring_sides[i], path.in, sizeof(d->ring_sides[i]));
                    ++starts;
                } else if (j == 5) {
                    dd_six_path *p = &loops->six[i][loops->six_count[i]++];
                    *p = path;
                    d->outside[p->leaf[0]][p->leaf_in[0]] = p;
                    ++six_starts;
                }
                break;
            }
        }
    }
    return starts == 5 * 4 && (!loops->six_enabled || six_starts == 75 * 6);
}
dd_gold_deductions *dd_gold_deductions_create(dd_gold_bridges *base, bool inventory, char *error,
                                              size_t capacity)
{
    int largest = 0;
    for (int a = 0; a < SIDES; ++a) {
        int degree = 0;
        for (int w = 0; w < DD_BRIDGE_WORDS; ++w)
            degree += __builtin_popcountll(base->mates[a][w]);
        if (degree > largest) largest = degree;
    }
    /* At most one record per directed path and possible first side along
     * the entire root-to-leaf path, including forced placements. */
    size_t max_records = inventory ? (size_t)CELLS * DD_BRIDGE_PATHS * largest : 0;
    const dd_gold_short_loops *loops = base->loops;
    size_t entries = 2 * SIDES * (loops ? loops->rows : SIDES);
    dd_gold_deductions *d =
        calloc(1, sizeof(*d) + entries * sizeof(labels) + max_records * sizeof(requirement));
    if (d) d->base = base;
    if (!d || !map_neighbors(d)) {
        snprintf(error, capacity, "could not initialize Gold bridge deductions");
        free(d);
        return NULL;
    }
    d->inventory = inventory;
    /* One allocation, with the 64-bit label sets before the smaller records. */
    d->via = (labels *)(d + 1);
    d->pending = (requirement *)(d->via + entries);
    for (int a = 0; a < SIDES; ++a) {
        for (int x = 0; x < SIDES; ++x) {
            if (base->mates[a][x / 64] & (UINT64_C(1) << (x % 64))) d->mates[a][d->degree[a]++] = x;
        }
    }
    /* A--X--Y--B. Given the middle side on X, B's side and the turn at Y,
     * which distinct tile labels can fill Y? Contacts exclude X and B.
     * The label at A is excluded separately during lookup. */
    for (int b = 0; b < SIDES; ++b) {
        for (int j = 0; j < d->degree[b]; ++j) {
            int y = d->mates[b][j];
            int label = y / 3;
            for (int ty = 0; ty < 2; ++ty) {
                int mid_y = turn_side(y, ty);
                for (int k = 0; k < d->degree[mid_y]; ++k) {
                    int mid_x = d->mates[mid_y][k];
                    uint64_t bit = UINT64_C(1) << (label % 64);
                    if (!loops) {
                        d->via[via_index(mid_x, b, ty)][label / 64] |= bit;
                        continue;
                    }
                    /* Contract B into Y, then Y into X. Compare the resulting
                     * connections on X with each reachable contribution of A. */
                    int from_b = loops->across[y][b][DD_SEPARATE];
                    int right = loops->across[mid_x][mid_y][from_b];
                    for (int left = 0; left < DD_CLOSED; ++left) {
                        int row = loops->row[mid_x][left];
                        if (left && !row) continue;
                        if (dd_join_links(left, right) != DD_CLOSED)
                            d->via[via_index(row, b, ty)][label / 64] |= bit;
                    }
                }
            }
        }
    }
    return d;
}
static bool supported(const labels candidates, const labels available)
{
    for (int w = 0; w < WORDS; ++w)
        if (candidates[w] & available[w]) return true;
    return false;
}
/* Project a newly activated path onto X. Its reverse projects onto Y.
 * A physical side facing A determines one legal pose at X. */
static bool project(dd_gold_deductions *d, const int *placed, int start, int side, int end, int other,
                    int tx, int ty, uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS], int *counts,
                    int *tail)
{
    int a = d->base->side[placed[start]][side];
    int b = d->base->side[placed[end]][other];
    int x = d->neighbor[start][side], y = d->neighbor[end][other];
    uint64_t keep[DD_SEARCH_MAX_LITERAL_WORDS] = {0};
    labels except_a;
    memset(except_a, 0xff, sizeof(except_a));
    except_a[(a / 3) / 64] &= ~(UINT64_C(1) << ((a / 3) % 64));
    int kept = 0;
    for (int i = 0; i < d->degree[a]; ++i) {
        int face = d->mates[a][i];
        if (face / 3 == b / 3) continue;
        int lit = (face / 3) * DD_TILE_ORIENTATIONS + d->rotation[start][side][face % 3];
        uint64_t bit = UINT64_C(1) << (lit % 64);
        if (!(domains[x][lit / 64] & bit)) continue;
        int row = turn_side(face, tx);
        const dd_gold_short_loops *loops = d->base->loops;
        if (loops) row = loops->row[row][loops->across[face][a][DD_SEPARATE]];
        int key = via_index(row, b, ty);
        if (!supported(d->via[key], except_a)) continue;
        keep[lit / 64] |= bit;
        ++kept;
        if (d->inventory && placed[y] < 0) d->pending[(*tail)++] = (requirement){x, y, lit, key};
    }
    if (!kept) return false;
    if (kept < counts[x]) {
        memcpy(domains[x], keep, sizeof(keep));
        counts[x] = kept;
    }
    return true;
}
/* A path's projected supports are existential. Once a particular filling
 * is chosen it must work in its own right. Also cover the other four-cell
 * tree, a centre with three leaves. No connectivity survives this call. */
static bool local_cycle(const dd_gold_deductions *d, const int *placed, int x, int lit)
{
    const dd_gold_short_loops *loops = d->base->loops;
    const uint16_t *side = d->base->side[lit];
    if (d->on_ring[x]) {
        const uint8_t *p = d->ring_cells[x], *s = d->ring_sides[x];
        if (placed[p[1]] >= 0 && placed[p[2]] >= 0 && placed[p[3]] >= 0 &&
            dd_gold_ring_cycle(loops, side[s[0]], d->base->side[placed[p[1]]][s[1]],
                               d->base->side[placed[p[2]]][s[2]], d->base->side[placed[p[3]]][s[3]]))
            return true;
    }
    int links[3] = {0}, combined = DD_SEPARATE;
    for (int s = 0; s < 3; ++s) {
        int leaf = placed[d->neighbor[x][s]];
        if (leaf < 0) continue;
        int other = d->base->side[leaf][d->back[x][s]];
        links[s] = loops->across[side[s]][other][DD_SEPARATE];
        combined = dd_join_links(combined, links[s]);
        if (combined == DD_CLOSED) return true;
    }
    if (!combined) return false;
    /* A--X--Y--B. Both leaves must supply a return path to participate.
     * On the X side use only A's link, excluding the Y being examined. */
    for (int s = 0; s < 3; ++s) {
        int y = d->neighbor[x][s];
        if (placed[y] < 0) continue;
        int first = links[(s + 1) % 3], second = links[(s + 2) % 3];
        if (!first && !second) continue;
        int back = d->back[x][s];
        const uint16_t *ys = d->base->side[placed[y]];
        for (int t = 0; t < 3; ++t) {
            int b = placed[d->neighbor[y][t]];
            if (t == back || b < 0) continue;
            int other = d->base->side[b][d->back[y][t]];
            int right = loops->across[ys[t]][other][DD_SEPARATE];
            if (!right) continue;
            int through = loops->across[side[s]][ys[back]][right];
            if (dd_join_links(first, through) == DD_CLOSED ||
                dd_join_links(second, through) == DD_CLOSED)
                return true;
        }
    }
    return false;
}
static bool filter_center(dd_gold_deductions *d, const int *placed, int x,
                          uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS], int *counts)
{
    const uint8_t *n = d->neighbor[x];
    if ((placed[n[0]] >= 0) + (placed[n[1]] >= 0) + (placed[n[2]] >= 0) < 2) return true;
    if (placed[x] >= 0) return !local_cycle(d, placed, x, placed[x]);
    for (int w = 0; w < DD_SEARCH_MAX_LITERAL_WORDS; ++w) {
        uint64_t bits = domains[x][w];
        while (bits) {
            int bit = __builtin_ctzll(bits);
            bits &= bits - 1;
            if (!local_cycle(d, placed, x, 64 * w + bit)) continue;
            domains[x][w] &= ~(UINT64_C(1) << bit);
            ++d->base->local_removed;
            if (--counts[x] == 0) return false;
        }
    }
    return true;
}
/* Check a ring with exactly one additional tile. If the ring is full,
 * test each possible return link once, even if many leaf poses supply it.
 * With a gap on the ring the leaf must already be fixed. */
static bool filter_attached(dd_gold_bridges *base, const int *placed, const dd_six_path *p, int side[6],
                            int gap, int centers, uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS],
                            int *counts)
{
    const dd_gold_short_loops *loops = base->loops;
    for (int j = 0; j < centers; ++j) {
        int leaf = p->leaf[j], lit = placed[leaf], in = p->leaf_in[j];
        if (j != gap && !loops->returns[side[j]]) continue;
        if (lit >= 0) {
            int other = base->side[lit][in];
            if (gap < 0) {
                int link = loops->across[turn_side(side[j], 1)][other][DD_SEPARATE];
                if (link && dd_gold_attached_cycle(loops, side, j, link)) return false;
                continue;
            }
            int x = p->cell[gap];
            for (int w = 0; w < DD_SEARCH_MAX_LITERAL_WORDS; ++w) {
                uint64_t bits = domains[x][w];
                while (bits) {
                    int bit = __builtin_ctzll(bits);
                    bits &= bits - 1;
                    side[gap] = base->side[64 * w + bit][p->in[gap]];
                    int link = loops->across[turn_side(side[j], 1)][other][DD_SEPARATE];
                    if (!link || !dd_gold_attached_cycle(loops, side, j, link)) continue;
                    domains[x][w] &= ~(UINT64_C(1) << bit);
                    ++base->attached_removed;
                    if (--counts[x] == 0) return false;
                }
            }
        } else if (gap < 0) {
            unsigned bad = 0;
            for (unsigned links = loops->returns[side[j]]; links; links &= links - 1) {
                int link = __builtin_ctz(links);
                if (dd_gold_attached_cycle(loops, side, j, link)) bad |= 1U << link;
            }
            if (!bad) continue;
            int external = turn_side(side[j], 1);
            for (int w = 0; w < DD_SEARCH_MAX_LITERAL_WORDS; ++w) {
                uint64_t bits = domains[leaf][w];
                while (bits) {
                    int bit = __builtin_ctzll(bits);
                    bits &= bits - 1;
                    int other = base->side[64 * w + bit][in];
                    if (!(bad & (1U << loops->across[external][other][DD_SEPARATE]))) continue;
                    domains[leaf][w] &= ~(UINT64_C(1) << bit);
                    ++base->attached_removed;
                    if (--counts[leaf] == 0) return false;
                }
            }
        }
    }
    return true;
}
/* Only inspect rings incident to a new placement. Five fixed cells suffice
 * to test every remaining pose of the sixth. No cross-domain iteration. */
static bool filter_six(dd_gold_deductions *d, const int *placed, const int *parent, int start,
                       uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS], int *counts)
{
    dd_gold_bridges *base = d->base;
    const dd_gold_short_loops *loops = base->loops;
    int rings = loops->six_count[start];
    for (int n = 0; n < rings + (loops->attached ? 3 : 0); ++n) {
        /* If only the leaf is new, its neighbour's opposite ring may now
         * have just one missing tile. The leaf touches position zero. */
        bool outside = n >= rings;
        const dd_six_path *p = outside ? d->outside[start][n - rings] : &loops->six[start][n];
        if (!p) continue;
        int gap = -1, side[6], j;
        for (j = 0; j < 6; ++j) {
            int cell = p->cell[j], lit = placed[cell];
            if (lit < 0) {
                if (gap >= 0) break;
                gap = j;
            } else {
                /* Lowest new cell handles a ring with simultaneous placements. */
                if ((outside || cell < start) && (!parent || parent[cell] < 0)) break;
                side[j] = base->side[lit][p->in[j]];
                if (outside && j == 0 && !loops->returns[side[0]]) break;
            }
        }
        if (j < 6) continue;
        if (outside) {
            if (!filter_attached(base, placed, p, side, gap, 1, domains, counts)) goto attached_dead;
            continue;
        }
        if (gap < 0) {
            if (dd_gold_six_cycle(loops, side)) goto six_dead;
        } else {
            int x = p->cell[gap];
            for (int w = 0; w < DD_SEARCH_MAX_LITERAL_WORDS; ++w) {
                uint64_t bits = domains[x][w];
                while (bits) {
                    int bit = __builtin_ctzll(bits);
                    bits &= bits - 1;
                    side[gap] = base->side[64 * w + bit][p->in[gap]];
                    if (!dd_gold_six_cycle(loops, side)) continue;
                    domains[x][w] &= ~(UINT64_C(1) << bit);
                    ++base->six_removed;
                    if (--counts[x] == 0) goto six_dead;
                }
            }
        }
        if (loops->attached && !filter_attached(base, placed, p, side, gap, 6, domains, counts))
            goto attached_dead;
    }
    return true;
six_dead:
    ++base->six_rejected;
    return false;
attached_dead:
    ++base->attached_rejected;
    return false;
}
/* One complete snapshot covers every fixed circuit and every candidate
 * that would close a circuit by itself. Ensure the full single-cell
 * return test is active before omitting any smaller loop checks.
 * Counting all blanks as unused gives a lower bound on the remaining
 * printed tiles. Four of them have at least eight open tile ends. */
static bool covers_local_cycles(const dd_gold_deductions *d, const int *assigned)
{
    if (!d->base->loops) return false;
    int need = CELLS - d->base->loops->printed + DD_TILE_MAX_SEGMENTS + 1;
    for (int i = 0; i < CELLS; ++i)
        if (assigned[i] < 0 && --need == 0) return true;
    return false;
}
static inline bool real_contact(const dd_gold_bridges *base, int a, int b)
{
    return (base->mates[a][b / 64] >> (b % 64)) & 1;
}
/* For A-X-Y-B the actual placement of Y witnesses X's inventory
 * projection and vice versa. All four labels are distinct. Check all
 * three contacts against the full, symmetric physical mate table,
 * including reserved partners. Matching seam masks alone cannot prove
 * this. Any local cycle will be detected by the full snapshot. */
static inline bool witnessed_bridge(const dd_gold_deductions *d, const int *placed, int a,
                                    dd_bridge_path p)
{
    int b = p.end;
    int x = d->neighbor[a][p.first_side];
    int y = d->neighbor[b][p.last_side];
    if (placed[x] < 0 || placed[y] < 0) return false;
    const dd_gold_bridges *base = d->base;
    int u = base->side[placed[x]][d->back[a][p.first_side]];
    int v = base->side[placed[y]][d->back[b][p.last_side]];
    return real_contact(base, base->side[placed[a]][p.first_side], u) &&
           real_contact(base, base->side[placed[b]][p.last_side], v) &&
           real_contact(base, turn_side(u, p.turns / 2), turn_side(v, p.turns % 2));
}
bool bridge_filter(const int *assigned, const int *parent, int depth,
                   uint64_t domains[][DD_SEARCH_MAX_LITERAL_WORDS], int *counts, void *user)
{
    dd_gold_deductions *d = user;
    int tail = depth ? d->end[depth - 1] : 0;
    bool covered = covers_local_cycles(d, assigned);
    labels available;
    memset(available, 0xff, sizeof(available));
    for (int i = 0; i < CELLS; ++i) {
        if (assigned[i] < 0) continue;
        int label = assigned[i] / DD_TILE_ORIENTATIONS;
        available[label / 64] &= ~(UINT64_C(1) << (label % 64));
        if (parent && parent[i] >= 0) continue;
        if (!covered && d->base->loops) {
            if (d->base->loops->six_enabled && !filter_six(d, assigned, parent, i, domains, counts)) {
                ++d->base->rejected;
                return false;
            }
            /* The new tile is either a centre itself or a leaf immediately
             * next to one. Include root clues and simultaneous forced moves. */
            for (int k = 0; k < 4; ++k) {
                int x = k == 0 ? i : d->neighbor[i][k - 1];
                if (!filter_center(d, assigned, x, domains, counts)) {
                    ++d->base->local_rejected;
                    ++d->base->rejected;
                    return false;
                }
            }
        }
        for (int j = 0; j < DD_BRIDGE_PATHS; ++j) {
            dd_bridge_path p = d->base->paths[i][j];
            int b = p.end;
            if (assigned[b] < 0) continue;
            // Visit the path only once when both ends are new.
            if (b < i && (!parent || parent[b] < 0)) continue;
            if (covered && witnessed_bridge(d, assigned, i, p)) continue;
            int tx = p.turns / 2, ty = p.turns % 2;
            if (!project(d, assigned, i, p.first_side, b, p.last_side, tx, ty, domains, counts,
                         &tail) ||
                !project(d, assigned, b, p.last_side, i, p.first_side, ty, tx, domains, counts,
                         &tail)) {
                ++d->base->rejected;
                return false;
            }
        }
    }
    d->end[depth] = tail;
    for (int j = 0; j < tail; ++j) {
        requirement r = d->pending[j];
        if (assigned[r.y] >= 0) continue; // A filled Y needs no unused copy.
        uint64_t *word = &domains[r.x][r.literal / 64];
        uint64_t bit = UINT64_C(1) << (r.literal % 64);
        if (!(*word & bit) || supported(d->via[r.key], available)) continue;
        *word &= ~bit;
        ++d->removed;
        if (--counts[r.x] == 0) {
            ++d->pruned;
            ++d->base->rejected;
            return false;
        }
    }
    return true;
}

typedef uint64_t poses[DD_SEARCH_MAX_LITERAL_WORDS];
static poses fits[3][SIDES];
/* A neighbour offers physical side a. Which literals fit on local side s?
 * Keep both parities in this immutable table. The actual cell's domain
 * always fixes the allowed parity, including below the equator. */
static void prepare_contacts(const dd_gold_deductions *d)
{
    memset(fits, 0, sizeof(fits));
    for (int lit = 0; lit < DD_SEARCH_MAX_LITERALS; ++lit) {
        for (int s = 0; s < 3; ++s) {
            int face = d->base->side[lit][s];
            for (int k = 0; k < d->degree[face]; ++k) {
                int a = d->mates[face][k];
                fits[s][a][lit / 64] |= UINT64_C(1) << (lit % 64);
            }
        }
    }
}

/* Factor the complementary arc around a physical vertex.
 * For an occupied arc ending at side a and resuming at side b,
 * choose one (or both) outer seats of the gap. Every middle pose
 * then comes from a precomputed list of oriented two-seam joins.
 * Filter by the actual remaining rows and all fixed paths once. */
/* Follow a physical vertex in canonical +1 order on either hemisphere.
 * Store every starting seat and its incoming local side. */
typedef struct {
    uint8_t n, cell[6], in[6];
} vertex_arc;
static vertex_arc vertex[CELLS][3];
static void prepare_vertices(const dd_gold_deductions *d)
{
    int types[7] = {0};
    for (int i = 0; i < CELLS; ++i)
        for (int s = 0; s < 3; ++s) {
            int x = i, in = s;
            vertex_arc *v = &vertex[i][s];
            v->n = 0;
            do {
                if (v->n >= 6) abort();
                v->cell[v->n] = x;
                v->in[v->n++] = in;
                int p = d->neighbor[x][in], t = d->back[x][in];
                int o = d->rotation[p][t][0];
                int out = dd_tile_local_side_for_canonical(o, 1);
                in = d->back[x][out];
                x = d->neighbor[x][out];
            } while (x != i);
            if (in != s || v->n < 4) abort();
            ++types[v->n];
        }
    if (types[4] != 20 || types[5] != 10 || types[6] != 450) abort();
}
static uint16_t arc_pose[CELLS][3][SIDES];
static uint32_t arc_start[SIDES][SIDES + 1];
static uint16_t *arc_mid;
static void prepare_arcs(const dd_gold_deductions *d)
{
    const dd_gold_bridges *base = d->base;
    prepare_vertices(d);
    for (int i = 0; i < CELLS; ++i)
        for (int s = 0; s < 3; ++s) {
            int prev = d->neighbor[i][s], back = d->back[i][s];
            for (int a = 0; a < SIDES; ++a) {
                int l = 6 * (a / 3) + d->rotation[prev][back][a % 3];
                if (base->side[l][s] != a) abort();
                arc_pose[i][s][a] = l;
            }
        }
    /* Build the inverse of the outgoing relation. The same row works
     * at every vertex and on both hemispheres of the surface. */
    uint64_t prev[SIDES][DD_BRIDGE_WORDS] = {{0}};
    size_t limit = 0;
    for (int a = 0; a < SIDES; ++a) {
        limit += (size_t)d->degree[a] * d->degree[turn_side(a, 0)];
        for (int i = 0; i < d->degree[a]; ++i) {
            int x = turn_side(d->mates[a][i], 1);
            prev[a][x / 64] |= UINT64_C(1) << (x % 64);
        }
    }
    free(arc_mid);
    arc_mid = malloc((limit + 1) * sizeof(*arc_mid));
    if (!arc_mid) abort();
    size_t index = 0;
    for (int a = 0; a < SIDES; ++a) {
        for (int b = 0; b < SIDES; ++b) {
            arc_start[a][b] = index;
            if (a / 3 == b / 3) continue;
            for (int w = 0; w < DD_BRIDGE_WORDS; ++w)
                for (uint64_t bits = base->mates[a][w] & prev[b][w]; bits; bits &= bits - 1) {
                    if (index >= limit) abort();
                    arc_mid[index++] = 64 * w + __builtin_ctzll(bits);
                }
        }
        arc_start[a][SIDES] = index;
    }
}
static inline bool arc_has(const poses row, int l)
{
    return (row[l / 64] >> (l % 64)) & 1;
}
static bool arc_gap(const dd_gold_deductions *d, const vertex_arc *v, int start, int n,
                    const int *assigned, poses *domains, int *counts, const route_edges *paths)
{
    int stop = (start + n) % v->n;
    int a = turn_side(d->base->side[assigned[v->cell[start - 1]]][v->in[start - 1]], 0);
    int b = d->base->side[assigned[v->cell[stop]]][v->in[stop]];
    int x[3], lit[3];
    const uint16_t *pose[3];
    poses keep[3] = {{0}};
    for (int i = 0; i < n; ++i) {
        x[i] = v->cell[start + i];
        pose[i] = arc_pose[x[i]][v->in[start + i]];
    }
    for (int i = 0; i < d->degree[a]; ++i) {
        int l = d->mates[a][i];
        lit[0] = pose[0][l];
        if (!arc_has(domains[x[0]], lit[0])) continue;
        int left = turn_side(l, 0);
        for (int j = 0; j < (n == 2 ? 1 : d->degree[b]); ++j) {
            int right = b;
            if (n == 3) {
                right = turn_side(d->mates[b][j], 1);
                if (right / 3 == l / 3) continue;
                lit[2] = pose[2][right];
                if (!arc_has(domains[x[2]], lit[2])) continue;
            }
            for (uint32_t k = arc_start[left][right]; k < arc_start[left][right + 1]; ++k) {
                lit[1] = pose[1][arc_mid[k]];
                if (!arc_has(domains[x[1]], lit[1])) continue;
                if (!patch_possible(paths, x, lit, n)) continue;
                for (int q = 0; q < n; ++q)
                    keep[q][lit[q] / 64] |= UINT64_C(1) << (lit[q] % 64);
            }
        }
    }
    for (int i = 0; i < n; ++i) {
        if (n == 3 && i == 1) continue;
        int total = 0;
        for (int w = 0; w < DD_SEARCH_MAX_LITERAL_WORDS; ++w) {
            domains[x[i]][w] = keep[i][w];
            total += __builtin_popcountll(keep[i][w]);
        }
        if (!total) return false;
        counts[x[i]] = total;
    }
    return true;
}
static bool arc_filter(const dd_gold_deductions *d, const int *assigned, const int *parent,
                       poses *domains, int *counts, const route_edges *paths)
{
    for (int i = 0; i < CELLS; ++i) {
        if (assigned[i] < 0 || (parent && parent[i] >= 0)) continue;
        for (int s = 0; s < 3; ++s) {
            const vertex_arc *v = &vertex[i][s];
            int start = 0, n = 0, j;
            for (j = 1; j < v->n; ++j) {
                int x = v->cell[j];
                if (assigned[x] < 0) {
                    if (!n) start = j;
                    if (j != start + n || ++n > 3) break;
                } else if (x < i && (!parent || parent[x] < 0))
                    break;
            }
            if (j == v->n && n >= 2 && !arc_gap(d, v, start, n, assigned, domains, counts, paths))
                return false;
        }
    }
    return true;
}

static inline uint64_t unit(int i)
{
    return UINT64_C(1) << i;
}

static inline int first(uint64_t m)
{
    return __builtin_ctzll(m);
}

static bool keep_poses(poses *dom, int *counts, int x, const uint64_t *support)
{
    int sum = 0;
    for (int k = 0; k < 15; k++)
        sum += __builtin_popcountll(dom[x][k] &= support[k]);
    counts[x] = sum;
    return sum != 0;
}

typedef struct {
    uint64_t bits[3];
} stock;

static uint16_t enter_code[960][3], leave_code[960][3];
static void alphabet(void)
{
    int index[2048] = {0}, n = 0;
    for (int l = 0; l < 960; l++) {
        int a[3] = {0}, b[3] = {0};
        for (int j = 0; j < routing[l].count; j++) {
            int p = routing[l].ends[j];
            a[p / 11] |= 1 << (p % 11);
            b[p / 11] |= 1 << (10 - p % 11);
        }
        for (int s = 0; s < 3; s++) {
            if (!index[a[s]]) index[a[s]] = ++n;
            if (!index[b[s]]) index[b[s]] = ++n;
            if (n > 960) abort();
            enter_code[l][s] = index[a[s]];
            leave_code[l][s] = index[b[s]];
        }
    }
}

/* Contact support for every oriented central tile, using the actual
 * local sides. A neighbour with fewer candidates can contribute the
 * union of eligible centres first. All free contacts must then agree on
 * one central placement before anything is projected back out.
 * There is one fixed set of anchors. No work queues or repeated pass. */
static const uint64_t *reply_set[3][3][960];
static void build_reply_sets(const dd_gold_deductions *d)
{
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            for (int p = 0; p < 960; p++)
                reply_set[i][j][p] = fits[j][d->base->side[p][i]];
}
static inline int compatible_row(const uint64_t *row, const uint64_t *allowed)
{
    uint64_t any = 0;
    for (int k = 0; k < 15; k++)
        any |= row[k] & allowed[k];
    return any != 0;
}
static inline void offer_all(uint64_t *restrict into, const uint64_t *restrict from)
{
    for (int k = 0; k < 15; k++)
        into[k] |= from[k];
}
static inline int collect_centres(const poses allowed, const uint64_t *const *table, poses centre)
{
    poses candidates = {0};
    for (int w = 0; w < 15; w++)
        for (uint64_t z = allowed[w]; z; z &= z - 1)
            offer_all(candidates, table[64 * w + first(z)]);
    uint64_t any = 0;
    for (int w = 0; w < 15; w++)
        any |= (centre[w] &= candidates[w]);
    return any != 0;
}
static inline int direct_fan(const dd_gold_deductions *d, poses *dom, int *counts, int x,
                             const int *adj, const int *sides, int n, int how)
{
    poses arms[3] = {{0}}, keep = {0};
    const uint64_t *const *lookup[3];
    unsigned skip = 0;
    for (int i = 0; i < n; i++) {
        int y = adj[i], s = sides[i], t = d->back[x][s];
        lookup[i] = reply_set[s][t];
        if (how == 0) continue;
        if (how == 2 && counts[y] > 64) {
            skip |= 1u << i;
            continue;
        }
        if (how == 3 && counts[y] > counts[x]) {
            skip |= 1u << i;
            continue;
        }
        if (counts[y] * 2 <= counts[x]) {
            if (!collect_centres(dom[y], reply_set[t][s], dom[x])) return 0;
            skip |= 1u << i;
        }
    }
    int y = adj[0], z = adj[1], v = n == 3 ? adj[2] : 0;
    for (int w = 0; w < 15; w++)
        for (uint64_t h = dom[x][w]; h; h &= h - 1) {
            int l = 64 * w + first(h);
            const uint64_t *p = lookup[0][l];
            if (!(skip & 1) && !compatible_row(p, dom[y])) continue;
            const uint64_t *q = lookup[1][l];
            if (!(skip & 2) && !compatible_row(q, dom[z])) continue;
            if (n == 3) {
                const uint64_t *r = lookup[2][l];
                if (!(skip & 4) && !compatible_row(r, dom[v])) continue;
                offer_all(arms[2], r);
            }
            keep[w] |= unit(l % 64);
            offer_all(arms[0], p);
            offer_all(arms[1], q);
        }
    return keep_poses(dom, counts, x, keep) && keep_poses(dom, counts, y, arms[0]) &&
           keep_poses(dom, counts, z, arms[1]) && (n == 2 || keep_poses(dom, counts, v, arms[2]));
}
/* Tabulate the possible poses two or three seams beyond a fixed edge.
 * Every actual completion follows one of these paths. Forget repeated
 * labels and all restrictions except static contacts inside a ray.
 * The turn codes are intrinsic to each physical triangle. */
typedef struct {
    uint8_t source, first, second, goal, turn, back;
} ray;
static ray rays[CELLS][18];
static inline int bend(const dd_gold_deductions *d, int x, int in, int out)
{
    int l = arc_pose[x][in][0];
    int turn = d->base->side[l][out] - 1;
    if (turn < 0 || turn > 1 || d->base->side[l][in] != 0) abort();
    return turn;
}
static void precompute_rays(const dd_gold_deductions *d)
{
    for (int x = 0; x < CELLS; x++) {
        int q = 0, r = 6;
        for (int s = 0; s < 3; s++) {
            int y = d->neighbor[x][s], t = d->back[x][s];
            for (int u = 0; u < 3; u++)
                if (u != t) {
                    int z = d->neighbor[y][u], v = d->back[y][u], a = bend(d, y, t, u);
                    rays[x][q++] = (ray){s, y, y, z, a, v};
                    for (int w = 0; w < 3; w++)
                        if (w != v) {
                            int h = d->neighbor[z][w], k = d->back[z][w], b = bend(d, z, v, w);
                            rays[x][r++] = (ray){s, y, z, h, 2 + 2 * a + b, k};
                        }
                }
        }
        if (q != 6 || r != 18) abort();
    }
}
static bool dynamic_rays(const dd_gold_deductions *d, const int *a, const int *parent, poses *dom,
                         int *counts, int outward)
{
    for (int x = 0; x < CELLS; x++)
        if (a[x] >= 0 && (!parent || parent[x] < 0)) {
            for (int i = 0; i < 6; i++) {
                ray p = rays[x][i];
                int y = p.first, z = p.goal;
                if (a[y] >= 0 || a[z] >= 0) continue;
                int s = d->back[z][p.back];
                poses choices = {0};
                for (int w = 0; w < 15; w++)
                    for (uint64_t h = dom[y][w]; h; h &= h - 1) {
                        int l = 64 * w + first(h);
                        offer_all(choices, reply_set[s][p.back][l]);
                    }
                if (!keep_poses(dom, counts, z, choices)) return false;
            }
            if (outward)
                for (int i = 6; i < 18; i++) {
                    ray p = rays[x][i];
                    int y = p.second, z = p.goal;
                    if (a[p.first] >= 0 || a[y] >= 0 || a[z] >= 0) continue;
                    int s = d->back[z][p.back];
                    poses choices = {0};
                    for (int w = 0; w < 15; w++)
                        for (uint64_t h = dom[y][w]; h; h &= h - 1) {
                            int l = 64 * w + first(h);
                            offer_all(choices, reply_set[s][p.back][l]);
                        }
                    if (!keep_poses(dom, counts, z, choices)) return false;
                }
        }
    return true;
}
enum { MAX_CLAIMS = 20 };
/* The target cell, its entry side and a physical side on the source
 * determine a short, ordered list of eligible poses. Only the target's
 * orientation parity is relevant. Precompute in the original mate order. */
static uint16_t *responses[2][3][SIDES];
static uint16_t contact_pool[2][3][SIDES * SIDES];
static uint8_t cell_hand[CELLS];
static void prepare_replies(const dd_gold_deductions *d)
{
    build_reply_sets(d);
    precompute_rays(d);
    int sample[2] = {-1, -1};
    for (int x = 0; x < CELLS; x++) {
        cell_hand[x] = arc_pose[x][0][0] & 1;
        sample[cell_hand[x]] = x;
    }
    for (int p = 0; p < 2; p++)
        for (int t = 0; t < 3; t++) {
            if (sample[p] < 0) abort();
            uint16_t *head = contact_pool[p][t];
            for (int e = 0; e < SIDES; e++) {
                responses[p][t][e] = head;
                for (int i = 0; i < d->degree[e]; i++)
                    *head++ = arc_pose[sample[p]][t][d->mates[e][i]];
            }
        }
    for (int x = 0; x < CELLS; x++)
        for (int t = 0; t < 3; t++)
            if (memcmp(arc_pose[x][t], arc_pose[sample[cell_hand[x]]][t], sizeof arc_pose[x][t]))
                abort();
}
/* A hypothetical pose can oblige a specific reply at a neighbour, and
 * so on. Stop at a genuine choice or after a bounded number of seats.
 * Never discard a possibility because the budget was reached. The proof
 * only reads the original candidate sets. Each seat is entered at most
 * once in a row. Check every internal seam, even when stopping early. */
typedef struct {
    int n, cell[MAX_CLAIMS], pose[MAX_CLAIMS];
} conditional;

/* A zero separator follows every group of surviving alternatives.
 * To show that a proposed row R cannot be extended, mark all other
 * rows that require a tile spent by R at a DIFFERENT position.
 * Adding the first bit of each group carries into the separator exactly
 * when all its alternatives have been marked. A separator guarantees
 * that a carry cannot spill into a different group.
 */
/* Send all conditional rows through a boundary chain in parallel.
 * Bit i means that candidate i at its anchor has a possible walk.
 * All 64 lanes use the same printed side alphabet. A walk can reuse
 * pieces freely except those already claimed by the row in that lane.
 * Support is necessary. The chains are allowed to disagree. */
typedef struct {
    uint64_t alive, active, low, guards;
    const uint64_t *label, *cell, *literal;
} survey;
/* A pose's left-to-right mask already includes every denial at that seat.
 * Save one entry per reachable pose and reuse it in the opposite direction.
 * The continuing mask can only lose bits. */
typedef struct {
    uint64_t support;
    uint16_t pose, in, out;
} ticket;
static ticket queue[CELLS][64];
/* A single spanning tree per connected component of narrow vacant cells.
 * Keep one edge per non-root. Ignore all extra contacts, and allow reuse
 * of labels except for claims in the lane being tested. Each real completion
 * therefore survives in one lane per group at every seat.
 *
 * Tree messages carry one bit per conditional row, indexed by printed
 * edge marks. At forks AND the children for a single pose, then OR over
 * poses. If even one group is absent from a pose's support, that pose is
 * impossible in every completion. Dropping it from all lanes is safe. */
typedef struct {
    uint8_t side, child;
} twig;
typedef struct {
    int side, n, k;
    twig leaf[3];
} junction;
/* The grouped tape is sorted by pose, so all rotations of each piece
 * are consecutive. A lane present in exactly one group forces that piece
 * at this cell, including when the orientation is still unknown.
 * A fresh ledger for each traversal prevents duplicate charges. */
static inline uint64_t collect_forced(const ticket *t, int n, uint64_t any, uint64_t *ledger)
{
    uint64_t seen = 0, many = 0;
    for (int i = 0; i < n;) {
        int lab = t[i].pose / 6;
        uint64_t here = 0;
        do
            here |= t[i++].support;
        while (i < n && t[i].pose / 6 == lab);
        many |= seen & here;
        if (many == any) return 0;
        seen |= here;
    }
    uint64_t one = any & ~many;
    if (one)
        for (int i = 0; i < n; i++)
            ledger[t[i].pose / 6] |= one & t[i].support;
    return one;
}
static inline bool used(const stock *s, int q)
{
    return (s->bits[q / 384] & unit(q / 6 % 64)) != 0;
}
static inline void pay(stock *s, int q)
{
    s->bits[q / 384] |= unit(q / 6 % 64);
}
/* A row extends a parent already known to have no closed path. Test
 * cycles at their last newly added piece. Defer when the row could
 * contain every unplaced segment. */
static inline bool new_circuits(const route_edges *paths, const conditional *r, const uint8_t *at,
                                int start_at)
{
    if (paths->outside <= 2 * DD_TILE_MAX_SEGMENTS * r->n) return true;
    for (int i = start_at; i < r->n; i++) {
        int x = r->cell[i];
        const route_tile *p = &routing[r->pose[i]];
        const route_seam *links = paths->other[x];
        unsigned limit = (unsigned)i;
        for (int j = 0; j < p->count; j += 2) {
            int start = p->ends[j];
            route_seam t = links[start];
            if (at[t.cell] - 1u > limit || at[links[p->ends[j + 1]].cell] - 1u > limit) continue;
            do {
                int out = routing[r->pose[at[t.cell] - 1]].exit[t.entry];
                if (out == UINT8_MAX) abort();
                if (t.cell == x && out == start) return false;
                t = paths->other[t.cell][out];
            } while (at[t.cell] - 1u <= limit);
        }
    }
    return true;
}
/* A table row has a bit for each representative placement of the centre.
 * Dense layout in the order of the adjoining physical sides, then the
 * corner lists. Both sets of tables are built for these 160 labels. */
enum { MAX_PAIRS = 70038, MAX_STARS = 255967, MAX_ENTRIES = 6120 };
static unsigned STAR_PAIRS, STAR_COUNT, side_entries;
static bool STAR_GOLD;
static uint8_t star_deg[480];
static uint16_t star_side[MAX_ENTRIES];
static uint64_t star_all[MAX_STARS];
static unsigned char corner_data[16 * 1024 * 1024];
static size_t corner_bytes;
static unsigned read_byte(FILE *f)
{
    int n = fgetc(f);
    if (n == EOF) abort();
    return n;
}
static void read_lookup(FILE *f, bool historical)
{
    STAR_GOLD = historical;
    if (historical && fseek(f, 48 * 8, SEEK_SET)) abort();
    for (int i = 0; i < 480; i++) {
        unsigned d = read_byte(f);
        if (!d || d > 64) abort();
        star_deg[i] = d;
        side_entries += d;
    }
    for (int i = 0; i < 480; i += 3) {
        int a = star_deg[i], b = star_deg[i + 1], c = star_deg[i + 2];
        STAR_PAIRS += a * b + b * c + c * a;
        STAR_COUNT += a * b * c;
    }
    if (STAR_PAIRS > MAX_PAIRS || STAR_COUNT > MAX_STARS || side_entries > MAX_ENTRIES) abort();
    for (unsigned i = 0; i < side_entries; i++) {
        unsigned lo = read_byte(f);
        star_side[i] = lo + 256 * read_byte(f);
    }
    for (unsigned i = 0; i < STAR_COUNT; i++) {
        for (int k = 0; k < 6; k++)
            star_all[i] |= (uint64_t)read_byte(f) << (8 * k);
    }
    corner_bytes = fread(corner_data, 1, sizeof corner_data, f);
    if (!feof(f) || ferror(f)) abort();
}
/* Bring a centre back to face zero by a proper rotation. A half-turn
 * exchanges the poles and reverses the order within the row. The
 * orientation offset depends on which way this small triangle points. */
static uint8_t star_frame[CELLS][3];
static void init_frames(void)
{
    for (int x = 0; x < CELLS; ++x) {
        int row, col;
        if (!dd_gold_row_col_from_index(x % 16, &row, &col)) abort();
        const bool lower = x >= CELLS / 2;
        const int cell = lower ? dd_gold_local_index(row, dd_row_width(row) - 1 - col) : x % 16;
        const int shift = lower ? 1 + dd_gold_required_parity(x / 16, col) : 0;
        for (int k = 0; k < 3; ++k)
            star_frame[x][k] = 3 * cell + (k + shift) % 3;
    }
}
/* Physical A/B/C order. A mask bit indexes the representative placement
 * of the centre, never the position of the adjacent piece. */
static int star_loaded;
static uint8_t star_idx[SIDES][SIDES];
static uint32_t star_start[SIDES], star_base[160];
static uint64_t star_two[MAX_PAIRS], star_one[SIDES][64];
/* The earlier fast32 search skipped the outer layer. This setting
 * is used only to regenerate the twelve old trees from the original input. */
static bool archived_order;
static bool discovery_order;
#include "discovery.h"
/* The compiled data also specifies the order of the mates. Do not use
 * any bit from one catalogue on another, even with matching occupancies. */
static void read_stars(const dd_gold_deductions *d)
{
    size_t n = 0, r = 0, u = 0;
    memset(star_idx, 255, sizeof star_idx);
    for (int i = 0; i < SIDES; i++) {
        int j = 3 * (i / 3) + (i + 1) % 3;

        if (star_deg[i] > 64 || d->degree[i] > star_deg[i] ||
            (STAR_GOLD && d->degree[i] != star_deg[i]))
            abort();
        star_start[i] = r;
        r += star_deg[i] * star_deg[j];
        for (int k = 0; k < star_deg[i]; k++) {
            int b = star_side[u++];
            if (b >= SIDES || star_idx[i][b] != 255) abort();
            star_idx[i][b] = k;
        }
        for (int k = 0; k < d->degree[i]; k++)
            if (star_idx[i][d->mates[i][k]] == 255) abort();
    }
    if (r != STAR_PAIRS || u != side_entries) abort();
    for (int t = 0; t < 160; t++) {
        int i = 3 * t;
        star_base[t] = n;
        for (int a = 0; a < star_deg[i]; a++)
            for (int b = 0; b < star_deg[i + 1]; b++)
                for (int c = 0; c < star_deg[i + 2]; c++) {
                    if (n >= STAR_COUNT) abort();
                    uint64_t mask = star_all[n++];
                    if (mask >> 48) abort();
                    star_one[i][a] |= mask;
                    star_one[i + 1][b] |= mask;
                    star_one[i + 2][c] |= mask;
                    star_two[star_start[i] + a * star_deg[i + 1] + b] |= mask;
                    star_two[star_start[i + 1] + b * star_deg[i + 2] + c] |= mask;
                    star_two[star_start[i + 2] + c * star_deg[i] + a] |= mask;
                }
    }
    if (n != STAR_COUNT) abort();
    star_loaded = 1;
}
static inline uint64_t possibilities(int i, const int m[3])
{
    int a = m[0], b = m[1], c = m[2];
    if (a < 0) {
        if (b < 0) return c < 0 ? UINT64_MAX : star_one[i + 2][c];
        if (c < 0) return star_one[i + 1][b];
        return star_two[star_start[i + 1] + b * star_deg[i + 2] + c];
    }
    if (b < 0) {
        if (c < 0) return star_one[i][a];
        return star_two[star_start[i + 2] + c * star_deg[i] + a];
    }
    if (c < 0) return star_two[star_start[i] + a * star_deg[i + 1] + b];
    return star_all[star_base[i / 3] + (a * star_deg[i + 1] + b) * star_deg[i + 2] + c];
}
static inline uint64_t star_bit(int x, int l)
{
    return unit(star_frame[x][(l % 6) / 2]);
}
/* One projection from a placed centre. A neighbour outside the actual
 * fixed board is allowed every unused reply in the stored table. A pose
 * is deleted only when all completions of that physical star have failed. */
static inline int star_show(const dd_gold_deductions *d, const int *a, poses *dom, int *counts, int x)
{
    int l = a[x], i = 3 * (l / 6), m[3], n = 0;
    uint64_t bit = star_bit(x, l);
    for (int s = 0; s < 3; s++) {
        int j = d->base->side[l][s] - i, y = d->neighbor[x][s];
        int q = a[y];
        if (q < 0)
            m[j] = -1;
        else {
            int b = d->base->side[q][d->back[x][s]];
            m[j] = star_idx[i + j][b];
            if (m[j] == 255) return 0;
            ++n;
        }
    }
    if (!(possibilities(i, m) & bit)) return 0;
    if (n == 3 || !n) return 1;
    for (int s = 0; s < 3; s++) {
        int y = d->neighbor[x][s];
        if (a[y] >= 0) continue;
        int j = d->base->side[l][s] - i, back = d->back[x][s];
        int k = counts[y];
        for (int w = 0; w < 15; w++)
            for (uint64_t z = dom[y][w]; z; z &= z - 1) {
                int q = 64 * w + first(z), b = d->base->side[q][back];
                m[j] = star_idx[i + j][b];
                if (m[j] == 255 || !(possibilities(i, m) & bit)) {
                    dom[y][w] &= ~unit(q % 64);
                    --k;
                }
            }
        if (k <= 0) return 0;
        counts[y] = k;
        m[j] = -1;
    }
    return 1;
}
static int star_fixed(const dd_gold_deductions *d, const int *a, const int *parent, poses *dom,
                      int *counts)
{
    if (!star_loaded) abort();

    for (int i = 0; i < CELLS; i++)
        if (a[i] >= 0 && (!parent || parent[i] < 0)) {
            if (!star_show(d, a, dom, counts, i)) return 0;
            for (int j = 0; j < 3; j++) {
                int y = d->neighbor[i][j];
                if (a[y] >= 0 && parent && parent[y] >= 0 && !star_show(d, a, dom, counts, y)) return 0;
            }
        }
    return 1;
}
/* Ask about the actual neighbour chosen in a conditional row. Do not
 * give a hypothetical arm the privilege of restricting a sibling. */
static inline int star_claim(const dd_gold_deductions *d, const int *a, const conditional *r,
                             const uint8_t *at, int x, int l)
{
    int i = 3 * (l / 6), m[3];
    for (int s = 0; s < 3; s++) {
        int j = d->base->side[l][s] - i, y = d->neighbor[x][s];
        int q = at[y] ? r->pose[at[y] - 1] : a[y];
        m[j] = q < 0 ? -1 : star_idx[i + j][d->base->side[q][d->back[x][s]]];
        if (m[j] == 255) return 0;
    }
    return (possibilities(i, m) & star_bit(x, l)) != 0;
}
static inline int star_chain(const dd_gold_deductions *d, const int *a, const conditional *r,
                             const uint8_t *at)
{
    for (int j = 0; j < r->n; j++) {
        if (!star_claim(d, a, r, at, r->cell[j], r->pose[j])) return 0;
    }
    return 1;
}
/* Once the centre and two adjacent replies are known, complete the
 * vertex with at most three additional cells. The table may include
 * layouts impossible here, but must include every true completion. */
typedef struct {
    uint16_t incoming[3];
} remainder_path;
typedef struct {
    unsigned at;
    uint16_t n;
} remainder_list;
typedef struct {
    uint8_t count, seat[3], back[3];
} remainder_shape;
static remainder_shape shapes[160][3];
static remainder_list arclist[3][MAX_PAIRS];
static remainder_path *arcpaths;
static inline int move_forward(const dd_gold_deductions *d, int x, int in)
{
    int l = arc_pose[x][in][0];
    for (int s = 0; s < 3; s++)
        if (d->base->side[l][s] == 1) return s;
    abort();
}
static void build_arcs(const dd_gold_deductions *d)
{
    if (arcpaths) return;
    for (int x = 0; x < CELLS; x++)
        for (int s = 0; s < 3; s++) {
            remainder_shape *f = &shapes[x][s];
            /* s leads along the outgoing contact to the first neighbour. */
            int y = d->neighbor[x][s], entry = d->back[x][s];
            int n = 0;
            while (y != x) {
                int u = move_forward(d, y, entry);
                entry = d->back[y][u];
                y = d->neighbor[y][u];
                if (y != x) {
                    if (n >= 4) abort();
                    if (n < 3) {
                        f->seat[n] = y;
                        f->back[n] = entry;
                    }
                    n++;
                }
            }
            if (n < 2 || n > 4 || move_forward(d, x, entry) != s) abort();
            f->count = n - 1;
        }
    const unsigned char *start = corner_data, *end = corner_data + corner_bytes;
    unsigned total = 0;
    for (int pass = 0; pass < 2; pass++) {
        const unsigned char *p = start;
        for (int i = 0; i < 3; i++)
            for (unsigned j = 0; j < STAR_PAIRS; j++) {
                remainder_list *dest = &arclist[i][j];
                if (p >= end || *p > 33) abort();
                int n = *p++;
                if (!pass) {
                    dest->n = n;
                    dest->at = total;
                }
                if (n == 33) continue; /* No payload, no test. */
                if (end - p < 2 * n * (i + 1)) abort();
                if (!pass) {
                    total += n;
                    p += 2 * n * (i + 1);
                    continue;
                }
                for (int v = 0; v < n; v++) {
                    remainder_path *path = arcpaths + dest->at + v;
                    for (int w = 0; w <= i; w++, p += 2) {
                        path->incoming[w] = p[0] + 256 * p[1];
                        if (path->incoming[w] >= SIDES) abort();
                    }
                }
            }
        if (p != end) abort();
        if (!pass) {
            arcpaths = calloc(total + 1, sizeof(*arcpaths));
            if (!arcpaths) abort();
        }
    }
}

/* A reply needs 10 bits for the pose and six bits for the rank of
 * its side among the mates in the screened physical catalogue. Order
 * is the engine's original mate order, regardless of the sorted ranks. */
static uint16_t gate_replies[2][3][SIDES * 64], gate_offset[SIDES];
static uint8_t gate_local[6][3];
static void prepare_gate(const dd_gold_deductions *d)
{
    for (int s = 0; s < 3; ++s)
        for (int o = 0; o < 6; ++o)
            gate_local[o][d->base->side[o][s]] = s;
    for (int p = 0; p < 960; ++p)
        for (int s = 0; s < 3; ++s)
            if (gate_local[p % 6][d->base->side[p][s] % 3] != s) abort();
    int size = 0;
    for (int e = 0; e < SIDES; e++) {
        gate_offset[e] = size;
        if (d->degree[e] > 64) abort();
        for (int i = 0; i < d->degree[e]; i++, size++) {
            int r = star_idx[e][d->mates[e][i]];
            if (r >= star_deg[e] || r >= 64) abort();
            for (int hand = 0; hand < 2; hand++)
                for (int t = 0; t < 3; t++) {
                    int q = responses[hand][t][e][i];
                    if (q >= 960 || d->base->side[q][t] != d->mates[e][i]) abort();
                    gate_replies[hand][t][size] = (r << 10) | q;
                }
        }
    }
}
/* A query is fixed except for one neighbour's rank. Keys for both
 * corners and the four-piece mask are affine functions of that rank. */
typedef struct {
    const remainder_shape *f;
    const remainder_list *base;
    unsigned stride;
} gate_corner;
static inline int gate_support(const int *a, poses *dom, const conditional *r, const uint8_t *at,
                               const stock *paid, const gate_corner *corners, int count, int code)
{
    for (int j = 0; j < count; j++) {
        const gate_corner *corner = corners + j;
        const remainder_shape *f = corner->f;
        remainder_list list = corner->base[corner->stride * (code >> 10)];
        if (list.n > 32) continue;
        int i = 0;
        for (; i < list.n; ++i) {
            const remainder_path *path = arcpaths + list.at + i;
            int w = 0;
            for (; w < f->count; ++w) {
                int x = f->seat[w], q = arc_pose[x][f->back[w]][path->incoming[w]];
                int known = at[x] ? r->pose[at[x] - 1] : a[x];
                if (known >= 0 ? known != q : !arc_has(dom[x], q) || used(paid, q)) break;
            }
            if (w == f->count) {
                if (i) {
                    remainder_path *first_path = arcpaths + list.at;
                    remainder_path tmp = *first_path;
                    *first_path = first_path[i];
                    first_path[i] = tmp;
                }
                break;
            }
        }
        if (i == list.n) return 0;
    }
    return 1;
}
/*
 * For a possible y--z contact, pre-index the surviving contacts x--z
 * and z--w. Ignore the rest of the triangle rings in this *additional*
 * question. fast32's original vertex proof still runs before it. The
 * index is physical, so the same data serves either surface hand.
 */
typedef struct {
    uint64_t frames;
    unsigned delta;
    uint16_t incoming;
} edge_choice;
typedef struct {
    unsigned start;
    uint16_t count;
    uint8_t side;
} arm_list;
typedef struct {
    arm_list a[2];
    unsigned fixed;
} two_arms;
static two_arms direct_index[SIDES * 64];
static edge_choice direct_list[2 * MAX_PAIRS];
static unsigned star_stride(int e)
{
    int base = e - e % 3;
    return e % 3 == 0 ? star_deg[base + 1] * star_deg[base + 2] : (e % 3 == 1 ? star_deg[base + 2] : 1);
}
static void prepare_direct(const dd_gold_deductions *d)
{
    unsigned total = 0;
    for (int e = 0; e < SIDES; e++)
        for (int i = 0; i < d->degree[e]; i++) {
            int b = d->mates[e][i], rank = star_idx[b][e];
            if (rank >= star_deg[b]) abort();
            two_arms *pair = direct_index + gate_offset[e] + i;
            pair->fixed = star_base[b / 3] + rank * star_stride(b);
            for (int j = 0; j < 2; j++) {
                int h = b - b % 3 + (b + 1 + j) % 3;
                arm_list *row = pair->a + j;
                row->side = h % 3;
                row->start = total;
                for (int k = 0; k < d->degree[h]; k++) {
                    int l = d->mates[h][k], r = star_idx[h][l];
                    if (l / 3 == b / 3 || r >= star_deg[h]) abort();
                    unsigned index = j ? star_start[h] + r * star_deg[b] + rank
                                       : star_start[b] + rank * star_deg[h] + r;
                    if (index >= STAR_PAIRS) abort();
                    uint64_t frames = star_two[index];
                    if (!frames) continue;
                    if (total >= 2 * STAR_PAIRS) abort();
                    direct_list[total++] = (edge_choice){frames, r * star_stride(h), l};
                }
                row->count = total - row->start;
            }
            if (pair->a[1].count < pair->a[0].count) {
                arm_list tmp = pair->a[0];
                pair->a[0] = pair->a[1];
                pair->a[1] = tmp;
            }
        }
}
/* Test one four-piece star centred at z with its contact to y fixed.
 * A feasible solution supplies one actual x and one actual w. Even
 * when both separately have support those two choices must coexist in
 * a single catalogue row for the placement frame of z.
 *
 * The order of a physical row may change after a success. No row is
 * deleted. A previous success always rechecks live stock and domains.
 */
static inline void raise_reply(edge_choice *start, int i)
{
    if (i) {
        edge_choice tmp = start[0];
        start[0] = start[i];
        start[i] = tmp;
    }
}
static inline int links_here(const dd_gold_deductions *d, const conditional *r, const uint8_t *at,
                             int x, int s, int p)
{
    int u = (s + 1) % 3, v = (s + 2) % 3;
    int a = at[d->neighbor[x][u]], b = at[d->neighbor[x][v]];
    if (a && !arc_has(fits[u][d->base->side[r->pose[a - 1]][d->back[x][u]]], p)) return 0;
    if (b && !arc_has(fits[v][d->base->side[r->pose[b - 1]][d->back[x][v]]], p)) return 0;
    return 1;
}

/* Hints are keyed by an engine contact and tagged by 3*z+t+1.
 * Neither a collision nor a failed validation rejects a reply.
 * With z, t and contact fixed the pose q and its frame cannot vary.
 * Thus the two stored poses already obey the joint star predicate.
 * 960 poses fit in ten bits each and the nonzero tag fits in nine.
 */
typedef uint32_t witness_word;
static witness_word recent[SIDES * 64][8];
static inline witness_word encode_pair(int side, int u, int p, int l, int tag)
{
    return ((unsigned)tag << 20) | (side == u ? p | (l << 10) : l | (p << 10));
}
static inline int pair_live(const dd_gold_deductions *d, const conditional *r, const uint8_t *at,
                            poses *dom, const stock *paid, int z, int u, int v, int left, int right,
                            int extra, witness_word cache, int tag)
{
    if ((cache >> 20) != (unsigned)tag) return 0;
    int x = d->neighbor[z][u], w = d->neighbor[z][v], p = cache & 1023, l = (cache >> 10) & 1023;
    if (left >= 0 ? left != p : !arc_has(dom[x], p) || used(paid, p)) return 0;
    if (right >= 0 ? right != l : !arc_has(dom[w], l) || used(paid, l)) return 0;
    if (!extra) return 1;
    return links_here(d, r, at, x, d->back[z][u], p) && links_here(d, r, at, w, d->back[z][v], l);
}
/* No provisional links beyond x or w in this case. The first surviving
 * x sees w's complete list. When it fails, the live w's are exactly the
 * options independently allowed for the remaining x's. Bits refer to
 * the current order, which changes only on a successful return. */
static int free_star(const dd_gold_deductions *d, poses *dom, const stock *paid, int z, int q,
                     const two_arms *pair, witness_word *hint, int tag, int u, int v, int left,
                     int right)
{
    int s = gate_local[q % 6][pair->a[0].side], t = s == u ? v : u;
    int x = d->neighbor[z][s], w = d->neighbor[z][t];
    int b = d->back[z][s], c = d->back[z][t];
    int first_claim = s == u ? left : right, second_claim = s == u ? right : left;
    edge_choice *xs = direct_list + pair->a[0].start, *ws = direct_list + pair->a[1].start;
    uint64_t bit = star_bit(z, q), live = 0;
    for (int i = 0; i < pair->a[0].count; i++) {
        int p = arc_pose[x][b][xs[i].incoming];
        if (first_claim >= 0 ? first_claim != p : !arc_has(dom[x], p) || used(paid, p)) continue;
        if (!(xs[i].frames & bit)) continue;
        const uint64_t *table = star_all + pair->fixed + xs[i].delta;
        if (live) {
            for (uint64_t set = live; set; set &= set - 1) {
                int j = first(set);
                if (!(table[ws[j].delta] & bit)) continue;
                int l = arc_pose[w][c][ws[j].incoming];
                *hint = encode_pair(s, u, p, l, tag);
                raise_reply(xs, i);
                raise_reply(ws, j);
                return 1;
            }
            continue;
        }
        for (int j = 0; j < pair->a[1].count; j++) {
            int l = arc_pose[w][c][ws[j].incoming];
            if (second_claim >= 0 ? second_claim != l : !arc_has(dom[w], l) || used(paid, l)) continue;
            if (!(table[ws[j].delta] & bit)) {
                if (ws[j].frames & bit) live |= unit(j);
                continue;
            }
            *hint = encode_pair(s, u, p, l, tag);
            raise_reply(xs, i);
            raise_reply(ws, j);
            return 1;
        }
        if (!live) return 0;
    }
    return 0;
}
/* Join the two imposed contacts at one arm. Besides the contact with
 * z, suppose x must fit a provisional neighbour across another side.
 * Its incoming physical edge l then has to turn to either l+1 or l+2
 * (mod 3 on its own piece). Record all qualifying response indices
 * in engine order. An absent bit is independent of the evolving domains.
 */
static uint64_t seam_join[SIDES][2][SIDES];
typedef struct {
    uint8_t across[2][2];
} surroundings;
static surroundings beyond[CELLS][3];
static void prepare_seams(const dd_gold_deductions *d)
{
    memset(seam_join, 0, sizeof seam_join);
    for (int h = 0; h < SIDES; h++)
        for (int i = 0; i < d->degree[h]; i++) {
            int l = d->mates[h][i];
            for (int k = 0; k < 2; k++) {
                int next = l - l % 3 + (l + 1 + k) % 3;
                for (int j = 0; j < d->degree[next]; j++)
                    seam_join[h][k][d->mates[next][j]] |= unit(i);
            }
        }
    for (int z = 0; z < CELLS; z++)
        for (int t = 0; t < 3; t++)
            for (int i = 0; i < 2; i++) {
                int s = (t + i + 1) % 3, x = d->neighbor[z][s], b = d->back[z][s];
                for (int j = 0; j < 2; j++) {
                    int u = (b + j + 1) % 3;
                    beyond[z][t].across[i][j] = d->neighbor[x][u];
                    int turn = d->base->side[arc_pose[x][b][0]][u];
                    if (turn != 1 && turn != 2) abort();
                    for (int l = 0; l < SIDES; l++)
                        if (d->base->side[arc_pose[x][b][l]][u] != l - l % 3 + (l + turn) % 3) abort();
                }
            }
}
/* Only called if one or both arms border a provisional claim. Test
 * the sparse arm first. Use the original table on pairs, so every
 * other cross constraint including distinctness is unchanged. */
static int seam_star(const dd_gold_deductions *d, const int *a, const conditional *r, const uint8_t *at,
                     poses *dom, const stock *paid, int z, int q, const two_arms *pair,
                     witness_word *hint, int tag, int u, int v, int extra_left)
{
    int s = extra_left ? u : v, t = extra_left ? v : u;
    int x = d->neighbor[z][s], w = d->neighbor[z][t];
    int b = d->back[z][s], c = d->back[z][t];
    int h = d->base->side[q][s], side = h % 3;
    int left = at[x] ? r->pose[at[x] - 1] : a[x], right = at[w] ? r->pose[at[w] - 1] : a[w];
    uint64_t choices = UINT64_MAX;
    for (int j = 1; j <= 2; j++) {
        int k = (b + j) % 3, who = at[d->neighbor[x][k]];
        if (!who) continue;
        int turn = d->base->side[arc_pose[x][b][0]][k];
        int incoming = d->base->side[r->pose[who - 1]][d->back[x][k]];
        choices &= seam_join[h][turn - 1][incoming];
    }
    if (!choices) return 0;
    const uint16_t *list = gate_replies[cell_hand[x]][b] + gate_offset[h];
    const arm_list *opposite = pair->a + (pair->a[0].side == side);
    edge_choice *ws = direct_list + opposite->start;
    uint64_t bit = star_bit(z, q);
    unsigned step = star_stride(h);
    for (; choices; choices &= choices - 1) {
        int code = list[first(choices)], p = code & 1023;
        if (left >= 0 ? left != p : !arc_has(dom[x], p) || used(paid, p)) continue;
        const uint64_t *table = star_all + pair->fixed + step * (code >> 10);
        for (int j = 0; j < opposite->count; j++) {
            int l = arc_pose[w][c][ws[j].incoming];
            if (right >= 0 ? right != l : !arc_has(dom[w], l) || used(paid, l)) continue;
            if (!(table[ws[j].delta] & bit)) continue;
            if (!links_here(d, r, at, w, c, l)) continue;
            *hint = encode_pair(s, u, p, l, tag);
            raise_reply(ws, j);
            return 1;
        }
    }
    return 0;
}
/* Static link from each physically possible four-piece row to its
 * three distinct two-contact context keys, ordered by the outgoing
 * physical side, independent of the hand. A key plus a gap length
 * determines a complete catalogue list or the explicit skip marker. */
typedef struct {
    unsigned side[3];
} star_triplet;
static star_triplet star_keys[MAX_STARS];
static const remainder_shape *gaps_at[CELLS][6][3];
static void index_windows(void)
{
    unsigned n = 0;
    for (int e = 0; e < SIDES; e += 3) {
        if (star_base[e / 3] != n) abort();
        for (int a = 0; a < star_deg[e]; a++)
            for (int b = 0; b < star_deg[e + 1]; b++)
                for (int c = 0; c < star_deg[e + 2]; c++) {
                    if (n >= STAR_COUNT) abort();
                    star_keys[n++] = (star_triplet){{star_start[e] + a * star_deg[e + 1] + b,
                                                     star_start[e + 1] + b * star_deg[e + 2] + c,
                                                     star_start[e + 2] + c * star_deg[e] + a}};
                }
    }
    if (n != STAR_COUNT) abort();
    for (int x = 0; x < CELLS; x++)
        for (int o = 0; o < 6; o++)
            for (int j = 0; j < 3; j++)
                gaps_at[x][o][j] = &shapes[x][gate_local[o][(j + 1) % 3]];
}

/* A placed neighbour y fixes the directed contact to any pose q in
 * the adjoining domain at z. Check all three vertices at z once per
 * candidate, before speculative spending. Optionally do so at y too.
 * No conditional placement is shared between these calls. */
static uint16_t contact_index[SIDES][SIDES];
static void build_contacts(const dd_gold_deductions *d)
{
    memset(contact_index, 255, sizeof contact_index);
    for (int e = 0; e < SIDES; e++)
        for (int i = 0; i < d->degree[e]; i++)
            contact_index[e][d->mates[e][i]] = gate_offset[e] + i;
}
/* From each cell with a fixed neighbour, collect the union over
 * neighbours of all accepting stars. Check corner gaps for support,
 * but only restrict the neighbouring seats. */
typedef struct {
    poses neighbours[3];
} ring_union;
static void assert_disjoint(const dd_gold_deductions *d)
{
    for (int z = 0; z < CELLS; z++) {
        int seen[CELLS] = {0};
        ++seen[z];
        for (int s = 0; s < 3; s++) {
            if (seen[d->neighbor[z][s]]++) abort();
            const remainder_shape *f = &shapes[z][s];
            if (f->count < 1 || f->count > 3) abort();
            for (int j = 0; j < f->count; j++)
                if (seen[f->seat[j]]++) abort();
        }
    }
}
static inline void mark_pose(poses mask, int p)
{
    mask[p / 64] |= unit(p % 64);
}
static uint64_t contacts[960][3];
/* The gap opposite one arm has the same list for every choice of
 * that arm. Its only dependence on the arm is one forbidden label.
 * -1 certifies that removing this prohibition altogether cannot help.
 *  0 rejects just this pair. 1 means accepted or omitted. */
static inline int batch_test(const int *a, poses *dom, const remainder_shape *f, remainder_list r,
                             int avoid)
{
    if (r.n > 32) return 1;
    remainder_path *list = arcpaths + r.at;
    int answer = -1;
    for (int i = 0; i < r.n; i++) {
        int j = 0;
        for (; j < f->count; j++) {
            int x = f->seat[j], v = arc_pose[x][f->back[j]][list[i].incoming[j]];
            if (a[x] >= 0 ? a[x] != v : !arc_has(dom[x], v)) break;
            if (a[x] < 0 && v / 6 == avoid) {
                answer = 0;
                break;
            }
        }
        if (j == f->count) {
            if (i) {
                remainder_path tmp = list[i];
                list[i] = list[0];
                list[0] = tmp;
            }
            return 1;
        }
    }
    return answer;
}
/* Once q has a witness, a pair of already retained neighbour poses
 * cannot change the union. */
static inline int scatter_pose(const dd_gold_deductions *d, const int *a, poses *dom, int z, int q,
                               int t, int key, ring_union *all, int extra, int witnessed)
{
    const two_arms *pair = direct_index + key;
    if (extra < 0) memset(contacts[q], 0, sizeof contacts[q]);
    int s = gate_local[q % 6][pair->a[0].side], h = gate_local[q % 6][pair->a[1].side];
    int x = d->neighbor[z][s], w = d->neighbor[z][h], b = d->back[z][s], c = d->back[z][h];
    const edge_choice *xs = direct_list + pair->a[0].start, *ws = direct_list + pair->a[1].start;
    const remainder_shape **gaps = gaps_at[z][q % 6];
    uint64_t bit = star_bit(z, q), live = 0, need = 0;
    int ok = witnessed, replies[64], avoid[3] = {-1, -1, -1};
    int row = (pair->a[1].side + 1) % 3, col = (pair->a[0].side + 1) % 3;
    int order[3] = {0, 1, 2};
    if (extra >= 0) avoid[(d->base->side[q][t] + 1) % 3] = extra / 6;
    for (int j = 0; j < pair->a[1].count; j++) {
        int l = arc_pose[w][c][ws[j].incoming];
        if (a[w] >= 0 ? a[w] != l : !arc_has(dom[w], l)) continue;
        if (!(ws[j].frames & bit)) continue;
        replies[j] = l;
        live |= unit(j);
        if (a[w] < 0 && (extra < 0 || !arc_has(all->neighbours[h], l))) need |= unit(j);
    }
    if (!live) return 0;
    for (int i = 0; i < pair->a[0].count; i++) {
        int p = arc_pose[x][b][xs[i].incoming];
        if (a[x] >= 0 ? a[x] != p : !arc_has(dom[x], p)) continue;
        if (!(xs[i].frames & bit)) continue;
        int placed = a[x] >= 0 || (extra >= 0 && arc_has(all->neighbours[s], p));
        unsigned base = pair->fixed + xs[i].delta;
        avoid[(pair->a[0].side + 1) % 3] = p / 6;
        uint64_t choices = ok && placed ? need : live;
        while (choices) {
            int j = first(choices), l = replies[j];
            choices &= choices - 1;
            unsigned index = base + ws[j].delta;
            if (!(star_all[index] & bit)) continue;
            avoid[(pair->a[1].side + 1) % 3] = l / 6;
            const star_triplet *keys = star_keys + index;
            int m = 0;
            for (; m < 3; m++) {
                int k = order[m];
                const remainder_shape *f = gaps[k];
                remainder_list r = arclist[f->count - 1][keys->side[k]];
                int rc = batch_test(a, dom, f, r, avoid[k]);
                if (rc > 0) continue;
                if (rc < 0) {
                    if (k == row) choices = 0;
                    if (k == col) {
                        live &= ~unit(j);
                        need &= ~unit(j);
                    }
                }
                break;
            }
            if (m != 3) continue;
            ok = 1;
            mark_pose(all->neighbours[s], p);
            mark_pose(all->neighbours[h], l);
            if (extra < 0) {
                int es = d->base->side[q][s], eh = d->base->side[q][h];
                int ls = contact_index[es][xs[i].incoming] - gate_offset[es];
                int lh = contact_index[eh][ws[j].incoming] - gate_offset[eh];
                if ((unsigned)ls >= d->degree[es] || (unsigned)lh >= d->degree[eh]) abort();
                contacts[q][s] |= unit(ls);
                contacts[q][h] |= unit(lh);
            }
            need &= ~unit(j);
            /* Remaining pairs involving this p need only fill missing
             * choices of w. If all are covered, move to the next p. */
            choices &= need;
        }
    }
    return ok;
}
/* For each accepted contact z=q -> x=p at a new frontier, test
 * whether the same contact can be extended through x. Project to
 * both other neighbours of x.
 * One additional shell only. A completion must witness both stars.
 * No projected choice is asserted until all alternatives have run. */
static int second_shell(const dd_gold_deductions *d, const int *a, poses *dom, int *counts, int z,
                        int side)
{
    int x = d->neighbor[z][side], t = d->back[z][side];
    if (a[x] >= 0) return 1;
    ring_union out = {0};
    poses centres = {0};
    for (int k = 0; k < 15; k++)
        for (uint64_t bits = dom[z][k]; bits; bits &= bits - 1) {
            int q = 64 * k + first(bits), e = d->base->side[q][side], ok = 0;
            for (uint64_t set = contacts[q][side]; set; set &= set - 1) {
                int i = first(set);
                int p = arc_pose[x][t][d->mates[e][i]];
                if (!arc_has(dom[x], p)) continue;
                if (!scatter_pose(d, a, dom, x, p, t, gate_offset[e] + i, &out, q,
                                  ok && arc_has(centres, p)))
                    continue;
                ok = 1;
                mark_pose(centres, p);
            }
            if (!ok) {
                dom[z][k] &= ~unit(q % 64);
                if (!--counts[z]) return 0;
            }
        }
    if (!keep_poses(dom, counts, x, centres)) return 0;
    for (int s = 0; s < 3; s++) {
        int y = d->neighbor[x][s];
        if (s != t && a[y] < 0 && !keep_poses(dom, counts, y, out.neighbours[s])) return 0;
    }
    return 1;
}
static int spread_check(const dd_gold_deductions *d, const int *a, const int *parent, poses *dom,
                        int *counts)
{
    uint64_t active[3] = {0};
    for (int y = 0; y < CELLS; y++)
        if (a[y] >= 0 && (!parent || parent[y] < 0)) {
            for (int j = 0; j < 3; j++) {
                int z = d->neighbor[y][j];
                if (a[z] < 0) active[z / 64] |= unit(z % 64);
            }
        }
    for (int word = 0; word < 3; word++)
        for (uint64_t bits0 = active[word]; bits0; bits0 &= bits0 - 1) {
            int z = word * 64 + first(bits0);
            int t = 0;
            while (t < 3 && a[d->neighbor[z][t]] < 0)
                t++;
            if (t == 3) continue;
            int y = d->neighbor[z][t], e = d->base->side[a[y]][d->back[z][t]];
            ring_union keep = {0};
            for (int k = 0; k < 15; k++)
                for (uint64_t bits = dom[z][k]; bits; bits &= bits - 1) {
                    int q = 64 * k + first(bits), h = d->base->side[q][t];
                    int key = contact_index[e][h];
                    if (key != 65535 && scatter_pose(d, a, dom, z, q, t, key, &keep, -1, 0)) continue;
                    dom[z][k] &= ~unit(q % 64);
                    if (!--counts[z]) return 0;
                }
            for (int s = 0; s < 3; s++) {
                int x = d->neighbor[z][s];
                if (a[x] < 0 && !keep_poses(dom, counts, x, keep.neighbours[s])) return 0;
            }

            for (int k = 0; k < 3; k++)
                if (!second_shell(d, a, dom, counts, z, k)) return 0;
        }
    return 1;
}
static int packed_gate(const dd_gold_deductions *d, const int *a, poses *dom, int y, int p, int z,
                       int t, int e, const conditional *r, const uint8_t *at, const stock *paid,
                       int cap, int *out)
{
    int j = e % 3, base = e - j, g = base + (j + 1) % 3, h = base + (j + 2) % 3;
    int s = gate_local[p % 6][g % 3], b = gate_local[p % 6][h % 3];
    int x = d->neighbor[y][s], w = d->neighbor[y][b];
    int qx = at[x] ? r->pose[at[x] - 1] : a[x], qw = at[w] ? r->pose[at[w] - 1] : a[w];
    int count = 0;
    const uint64_t *masks = star_one[e];
    unsigned stride = 1;
    gate_corner corners[2];
    int right = -1;
    if (qx >= 0) {
        right = star_idx[g][d->base->side[qx][d->back[y][s]]];
        if (right == 255) return 0;
        const remainder_shape *f = &shapes[y][s];
        int offset = star_start[e] + right;
        corners[count++] = (gate_corner){f, arclist[f->count - 1] + offset, star_deg[g]};
        masks = star_two + offset;
        stride = star_deg[g];
    }
    if (qw >= 0) {
        int left = star_idx[h][d->base->side[qw][d->back[y][b]]];
        if (left == 255) return 0;
        const remainder_shape *f = &shapes[y][gate_local[p % 6][j]];
        int offset = star_start[h] + left * star_deg[e];
        corners[count++] = (gate_corner){f, arclist[f->count - 1] + offset, 1};
        if (right < 0)
            masks = star_two + offset;
        else {
            int m[3] = {0};
            m[g % 3] = right;
            m[h % 3] = left;
            masks = star_all + star_base[base / 3] +
                    (m[0] * star_deg[base + 1] + m[1]) * star_deg[base + 2] + m[2];
            stride = j == 0 ? star_deg[base + 1] * star_deg[base + 2] : j == 1 ? star_deg[base + 2] : 1;
        }
    }
    uint64_t bit = star_bit(y, p);
    int u = (t + 1) % 3, v = (t + 2) % 3;
    int hu = at[d->neighbor[z][u]], hv = at[d->neighbor[z][v]];
    int known_u = hu ? r->pose[hu - 1] : a[d->neighbor[z][u]];
    int known_v = hv ? r->pose[hv - 1] : a[d->neighbor[z][v]];
    int tag = 3 * z + t + 1;
    const surroundings *geom = &beyond[z][t];
    int lu = at[geom->across[0][0]] | at[geom->across[0][1]];
    int lv = at[geom->across[1][0]] | at[geom->across[1][1]];
    int gu = hu ? d->base->side[r->pose[hu - 1]][d->back[z][u]] : -1;
    int gv = hv ? d->base->side[r->pose[hv - 1]][d->back[z][v]] : -1;
    const uint16_t *replies = gate_replies[cell_hand[z]][t] + gate_offset[e];
    int n = 0;
    for (int i = 0; i < d->degree[e]; ++i) {
        int code = replies[i], q = code & 1023;
        if (!arc_has(dom[z], q) || used(paid, q)) continue;
        if (hu && !arc_has(fits[u][gu], q)) continue;
        if (hv && !arc_has(fits[v][gv], q)) continue;
        if (!(masks[stride * (code >> 10)] & bit)) continue;
        if (!gate_support(a, dom, r, at, paid, corners, count, code)) continue;
        if (!archived_order) {
            int key = gate_offset[e] + i;
            witness_word *hint = &recent[key][tag % 8];
            if (!pair_live(d, r, at, dom, paid, z, u, v, known_u, known_v, lu | lv, *hint, tag)) {
                if (lu | lv) {
                    if (!seam_star(d, a, r, at, dom, paid, z, q, direct_index + key, hint, tag, u, v,
                                   lu))
                        continue;
                } else if (!free_star(d, dom, paid, z, q, direct_index + key, hint, tag, u, v, known_u,
                                      known_v))
                    continue;
            }
        }
        out[n++] = q;
        if (n == cap) return n;
    }
    return n;
}
typedef struct {
    int seat, lit[2], entry;
} split_pair;

static inline __attribute__((always_inline)) int extend_row(const dd_gold_deductions *d, const int *a,
                                                            poses *dom, const route_edges *paths,
                                                            conditional *r, int initial, int x, int l,
                                                            stock *spent, uint8_t *at, split_pair *fork,
                                                            uint8_t *from, int entry)
{
    int cap = fork ? 3 : 2;
    from[initial] = entry;
    pay(spent, l);
    r->n = initial + 1;
    at[x] = r->n;
    r->cell[initial] = x;
    r->pose[initial] = l;
    for (int i = initial; i < r->n; i++) {
        int y = r->cell[i], p = r->pose[i];
        /* A forced or forked pose was chosen from the allowed replies
         * on its incoming seam. All other contacts still need testing. */
        static const uint8_t rest[4][3] = {{1, 2}, {0, 2}, {0, 1}, {0, 1, 2}};
        int in = from[i];
        for (int side = 0; side < 2 + (in == 3); side++) {
            int s = rest[in][side];
            int z = d->neighbor[y][s];
            if (a[z] >= 0) continue;
            int t = d->back[y][s], e = d->base->side[p][s];
            if (at[z]) {
                if (!arc_has(fits[t][e], r->pose[at[z] - 1])) return 0;
                continue;
            }
            if (r->n == MAX_CLAIMS) continue;
            int offer[3];
            int n = packed_gate(d, a, dom, y, p, z, t, e, r, at, spent, cap, offer);
            if (!n) return 0;
            if (n == 1) {
                int q = offer[0];
                from[r->n] = t;
                pay(spent, q);
                r->cell[r->n] = z;
                r->pose[r->n] = q;
                at[z] = ++r->n;
            } else if (n < cap) {
                *fork = (split_pair){z, {offer[0], offer[1]}, t};
                cap = 2;
            }
        }
    }
    if (r->n >= 2 && !star_chain(d, a, r, at)) return 0;
    return new_circuits(paths, r, at, initial ? initial : 1);
}
static __attribute__((noinline)) int join_rows(const dd_gold_deductions *d, const int *a, poses *dom,
                                               const route_edges *paths, conditional *r, int x, int l,
                                               int room)
{
    uint8_t at[CELLS] = {0};
    stock spent = {{0}};
    uint8_t from[MAX_CLAIMS];
    split_pair fork = {-1, {0, 0}, 3};
    if (!extend_row(d, a, dom, paths, r, 0, x, l, &spent, at, room > 1 ? &fork : NULL, from, 3))
        return 0;
    if (fork.seat < 0 || at[fork.seat] || r->n == MAX_CLAIMS) return 1;
    int size = r->n, done = 0;
    for (int j = 0; j < 2; j++) {
        int q = fork.lit[j];
        if (used(&spent, q)) continue;
        if (done) {
            memcpy(r[1].cell, r->cell, size * sizeof(int));
            memcpy(r[1].pose, r->pose, size * sizeof(int));
        }
        stock branch = spent;
        int ok = extend_row(d, a, dom, paths, r + done, size, fork.seat, q, &branch, at, NULL, from,
                            fork.entry);
        if (j == 0)
            for (int i = size; i < r->n; i++)
                at[r->cell[i]] = 0;
        done += ok;
    }
    return done;
}

enum { CODE_LIMIT = 96 };
static uint64_t msg[CELLS][CODE_LIMIT + 1];

static void check_codes(void)
{

    for (int l = 0; l < 960; l++)
        for (int s = 0; s < 3; s++)
            if (enter_code[l][s] > CODE_LIMIT || leave_code[l][s] > CODE_LIMIT) abort();
}
/* z is a subset of active. Subtract one at the low end of each group.
 * With nonempty groups no borrow reaches a guard. Otherwise the guard
 * of the first empty group becomes one, even across a word-length borrow. */
static inline int represented(uint64_t z, uint64_t low, uint64_t guards)
{
    return !((z - low) & guards);
}
static inline void drop(poses row, int l)
{
    row[l / 64] &= ~unit(l % 64);
}
static inline uint64_t relay(const ticket *t, int n, uint64_t any, uint64_t *ledger)
{
    if (n >= 2 && (t[0].support & t[1].support) == any && t[0].pose / 6 != t[1].pose / 6) return 0;
    return collect_forced(t, n, any, ledger);
}
static inline int inward_pass(const survey *h, const junction *q, int x, const uint64_t *ledger,
                              uint64_t *live, poses row, int n)
{
    uint64_t low = h->low, guards = h->guards, taken = h->cell[x], any = 0;
    uint64_t *dst = msg[x];
    if (q->side >= 0) memset(dst, 0, sizeof msg[0]);
    ticket *t = queue[x];
    int k = 0;
    for (int w = 0; w < 15; w++)
        for (uint64_t b = row[w]; b; b &= b - 1) {
            int l = 64 * w + first(b);
            uint64_t z =
                *live & ~ledger[l / 6] & (~(taken | h->label[l / 6]) | (taken & h->literal[l]));
            for (int j = 0; j < n; j++) {
                twig c = q->leaf[j];
                z &= msg[c.child][leave_code[l][c.side]];
            }
            if (!represented(z, low, guards)) {
                drop(row, l);
                continue;
            }
            int code = q->side < 0 ? 0 : enter_code[l][q->side];
            t[k++] = (ticket){z, l, code, 0};
            if (q->side >= 0) dst[code] |= z;
            any |= z;
        }
    *live = any;
    return k;
}
static inline int outward_pass(const survey *h, const junction *q, int x, const uint64_t *ledger,
                               uint64_t *live, poses row, int n)
{
    for (int j = 0; j < n; j++)
        memset(msg[q->leaf[j].child], 0, sizeof msg[0]);
    uint64_t any = 0, low = h->low, guards = h->guards;
    ticket *t = queue[x];
    int k = 0;
    for (int i = 0; i < q->k; i++) {
        int l = t[i].pose;
        uint64_t z = t[i].support & *live & ~ledger[l / 6];
        if (q->side >= 0) z &= msg[x][t[i].in];
        if (!represented(z, low, guards)) {
            drop(row, l);
            continue;
        }
        for (int j = 0; j < n; j++) {
            twig c = q->leaf[j];
            msg[c.child][leave_code[l][c.side]] |= z;
        }
        t[k++] = (ticket){z, l, 0, 0};
        any |= z;
    }
    *live = any;
    return k;
}
static bool forest(const dd_gold_deductions *d, const int *a, poses *dom, int *counts, survey *h)
{

    int cells[CELLS], m = 0;
    uint64_t inward[160] = {0}, outward[160] = {0}, one[CELLS];
    uint8_t available[CELLS];
    junction map[CELLS];
    for (int x = 0; x < CELLS; x++)
        available[x] = a[x] < 0 && counts[x] <= 64;
    for (int root = 0; root < CELLS; root++)
        if (available[root]) {
            int i = m;
            available[root] = 0;
            cells[m++] = root;
            map[root].side = -1;
            for (; i < m; i++) {
                int x = cells[i], n = 0;
                for (int s = 0; s < 3; s++) {
                    int y = d->neighbor[x][s];
                    if (!available[y]) continue;
                    available[y] = 0;
                    cells[m++] = y;
                    map[x].leaf[n++] = (twig){s, y};
                    map[y].side = d->back[x][s];
                }
                map[x].n = n;
            }
        }
    uint64_t live = h->alive;

    for (int i = m - 1; i >= 0; i--) {
        int x = cells[i];
        junction *q = map + x;
        int k = inward_pass(h, q, x, inward, &live, dom[x], q->n);
        if (!k) return false;
        q->k = k;
        relay(queue[x], k, live, inward);
    }

    for (int i = 0; i < m; i++) {
        int x = cells[i];
        junction *q = map + x;
        int k = outward_pass(h, q, x, outward, &live, dom[x], q->n);
        if (!k) return false;
        counts[x] = k;
        one[x] = relay(queue[x], k, live, outward);
    }

    for (int i = 0; i < m; i++) {
        int x = cells[i], n = counts[x];
        uint64_t any = 0;
        for (int j = 0; j < n; j++) {
            ticket r = queue[x][j];
            int l = r.pose;
            uint64_t z = r.support & live & (~outward[l / 6] | one[x]);
            if (!represented(z, h->low, h->guards)) {
                drop(dom[x], l);
                --counts[x];
                continue;
            }
            any |= z;
        }
        if (!any) return false;
        live = any;
    }
    h->alive = live;
    return true;
}
/* Each domain consists of fifteen 64-bit words. Group the first fourteen
 * into pairs. memcpy avoids stronger alignment and aliasing assumptions.
 * Never read past the fifteenth word. */
typedef uint64_t two_words __attribute__((vector_size(16)));
static inline two_words load_pair(const uint64_t *a)
{
    two_words p;
    memcpy(&p, a, sizeof p);
    return p;
}
static inline int shares(const poses a, const poses b)
{
    two_words z = {0, 0};
    for (int i = 0; i < 14; i += 2)
        z |= load_pair(a + i) & load_pair(b + i);
    return (z[0] | z[1] | (a[14] & b[14])) != 0;
}
static inline void combine(uint64_t *restrict a, const uint64_t *restrict b)
{
    for (int i = 0; i < 14; i += 2) {
        two_words p = load_pair(a + i) | load_pair(b + i);
        memcpy(a + i, &p, sizeof p);
    }
    a[14] |= b[14];
}
static inline int narrow(poses *dom, int *counts, int x, const uint64_t *restrict support)
{
    uint64_t *restrict row = dom[x];
    int total = 0;
    for (int i = 0; i < 14; i += 2) {
        two_words p = load_pair(row + i) & load_pair(support + i);
        memcpy(row + i, &p, sizeof p);
        total += __builtin_popcountll(p[0]) + __builtin_popcountll(p[1]);
    }
    total += __builtin_popcountll(row[14] &= support[14]);
    counts[x] = total;
    return total != 0;
}
static inline int fan_pair(const dd_gold_deductions *d, poses *dom, int *counts, int x, const int *adj,
                           const int *sides)
{
    int y = adj[0], z = adj[1];
    const uint64_t **p = reply_set[sides[0]][d->back[x][sides[0]]];
    const uint64_t **q = reply_set[sides[1]][d->back[x][sides[1]]];
    poses left = {0}, right = {0};
    int total = 0;
    for (int w = 0; w < 15; w++) {
        uint64_t keep = 0;
        for (uint64_t b = dom[x][w]; b; b &= b - 1) {
            int l = w * 64 + first(b);
            if (!shares(p[l], dom[y]) || !shares(q[l], dom[z])) continue;
            keep |= unit(l % 64);
            combine(left, p[l]);
            combine(right, q[l]);
            total++;
        }
        dom[x][w] = keep;
    }
    counts[x] = total;
    return total && narrow(dom, counts, y, left) && narrow(dom, counts, z, right);
}
/* Each choice at a small domain starts a conditional row. Extend by
 * necessary replies, allowing one binary split per choice. Use one bit per
 * row and one separator after each domain. All projection is by union
 * over surviving alternatives. A skipped domain gives no exclusions. */
static bool conditional_inventory(const dd_gold_deductions *d, const int *a, poses *dom, int *counts,
                                  const route_edges *paths)
{
    conditional rows[64];
    uint64_t label[160] = {0}, cell[160] = {0}, active = 0, low = 0, guards = 0;
    uint64_t literal[960];
    memset(literal, 0, sizeof literal);
    int n = 0;
    for (int x = 0; x < CELLS; x++)
        if (a[x] < 0 && counts[x] <= 6 && n + counts[x] < 64) {
            int begin = n;
            int room = 63 - n - counts[x];
            for (int w = 0; w < 15; w++)
                for (uint64_t h = dom[x][w]; h; h &= h - 1) {
                    int l = 64 * w + first(h);
                    int scope = join_rows(d, a, dom, paths, rows + n, x, l, room + 1);
                    if (scope > room + 1) abort();
                    room += 1 - scope;
                    for (int j = 0; j < scope; j++) {
                        conditional *r = rows + n;
                        uint64_t bit = unit(n++);
                        active |= bit;
                        for (int i = 0; i < r->n; i++) {
                            label[r->pose[i] / 6] |= bit;
                            cell[r->cell[i]] |= bit;
                            literal[r->pose[i]] |= bit;
                        }
                    }
                }
            if (begin == n) return false;
            low |= unit(begin);
            guards |= unit(n++);
        }
    uint64_t dead = 0;
    for (uint64_t b = active; b; b &= b - 1) {
        const conditional *r = &rows[first(b)];
        uint64_t incompatible = 0;
        for (int i = 0; i < r->n; i++) {
            int x = r->cell[i], l = r->pose[i];
            /* If a row mentions x as well, the same tile may describe
             * the same placement. Err on the side of accepting. */
            incompatible |= label[l / 6] & ~cell[x];
        }
        if ((incompatible + low) & guards) dead |= unit(first(b));
    }
    if ((dead + low) & guards) return false;
    uint64_t saved = active;
    for (uint64_t g = guards; g; g &= g - 1) {
        uint64_t group = (unit(first(g)) - 1) & active;
        active ^= group;
        group &= ~dead;
        const conditional *r = &rows[first(group)];
        for (int i = 0; i < r->n; i++) {
            int x = r->cell[i];
            /* Project only seats specified in every remaining row. */
            if ((group & cell[x]) != group) continue;
            poses keep = {0};
            for (uint64_t b = group; b; b &= b - 1) {
                const conditional *q = &rows[first(b)];
                int k = 0;
                while (k < q->n && q->cell[k] != x)
                    k++;
                if (k == q->n) abort();
                int l = q->pose[k];
                keep[l / 64] |= unit(l % 64);
            }
            if (!keep_poses(dom, counts, x, keep)) return false;
        }
    }
    if (saved) {
        survey h = {saved & ~dead, saved, low, guards, label, cell, literal};
        if (!forest(d, a, dom, counts, &h)) return false;
        if (h.alive == (saved & ~dead)) return true;
        dead = saved & ~h.alive;
        active = saved;
        for (uint64_t g = guards; g; g &= g - 1) {
            uint64_t group = (unit(first(g)) - 1) & active;
            active ^= group;
            group &= ~dead;
            const conditional *r = &rows[first(group)];
            for (int i = 0; i < r->n; i++) {
                int x = r->cell[i];
                /* Project only seats specified in every remaining row. */
                if ((group & cell[x]) != group) continue;
                poses keep = {0};
                for (uint64_t b = group; b; b &= b - 1) {
                    const conditional *q = &rows[first(b)];
                    int k = 0;
                    while (k < q->n && q->cell[k] != x)
                        k++;
                    if (k == q->n) abort();
                    int l = q->pose[k];
                    keep[l / 64] |= unit(l % 64);
                }
                if (!keep_poses(dom, counts, x, keep)) return false;
            }
        }
    }
    return true;
}
/* Rejection codes are recorded for byte comparison with the published
 * example. They are not evidence of impossibility in the Lean checker. */
static unsigned rejection;
static bool frontier_filter(const dd_gold_deductions *d, const int *a, const int *parent, poses *dom,
                            int *counts, const route_edges *paths)
{
    rejection = 4;
    if (!dynamic_rays(d, a, parent, dom, counts, 1)) return false;
    /* In the earlier journal, stage 5 was neighbourhood agreement.
     * In Schedule80 the same stage number denotes inventory failure. */
    if (discovery_order) rejection = 5;
    /* Select all centres once. A failed centre has no single orientation
     * consistent with all of its vacant neighbours. Keep the union of
     * their responses over the surviving centre choices. */
    int anchors[CELLS], num = 0;
    for (int x = 0; x < CELLS; x++)
        if (a[x] < 0 && counts[x] <= 64) anchors[num++] = x;
    for (int i = 0; i < num; i++) {
        int x = anchors[i], adj[3], sides[3], n = 0;
        for (int s = 0; s < 3; s++) {
            int y = d->neighbor[x][s];
            if (a[y] >= 0) continue;
            adj[n] = y;
            sides[n++] = s;
        }
        if (n < 2) continue;
        if (!(n == 2 ? fan_pair(d, dom, counts, x, adj, sides)
                     : direct_fan(d, dom, counts, x, adj, sides, n, 1)))
            return false;
    }
    rejection = 5;
    if (!discovery_order && !conditional_inventory(d, a, dom, counts, paths)) return false;
    rejection = 6;
    return archived_order || spread_check(d, a, parent, dom, counts);
}
static void prepare_corners(const dd_gold_deductions *d)
{
    /* Skipping the reverse of the incoming contact relies on symmetry. */
    for (int e = 0; e < SIDES; e++)
        for (int j = 0; j < d->degree[e]; j++) {
            int q = d->mates[e][j];
            if (!(d->base->mates[q][e / 64] & unit(e % 64))) abort();
        }
    alphabet();
    check_codes();
    read_stars(d);
    build_arcs(d);
    prepare_gate(d);
    prepare_direct(d);
    prepare_seams(d);
    index_windows();
    build_contacts(d);
    assert_disjoint(d);
    memset(recent, 0, sizeof recent);
}
static const dd_gold_deductions *selection;
static int pick_pair(const int *a, const poses *dom, const int *count, int best)
{
    if (best < 0 || count[best] <= 1 || count[best] > 8) return best;
    int minimum = count[best], width = minimum + 1;
    const dd_gold_deductions *d = selection;
    int low = 9999;
    for (int round = -1; round < CELLS; round++) {
        int x = round < 0 ? best : round;
        if (a[x] >= 0 || count[x] > width) continue;
        int neighbors[3], n = 0, score = 0;
        for (int s = 0; s < 3; s++)
            if (a[d->neighbor[x][s]] < 0) neighbors[n++] = s;
        if (!n) continue;
        for (int w = 0; w < 15; w++)
            for (uint64_t h = dom[x][w]; h; h &= h - 1) {
                int l = 64 * w + first(h), bound = minimum;
                for (int i = 0; i < n; i++) {
                    int s = neighbors[i], y = d->neighbor[x][s], back = d->back[x][s];
                    int b = d->base->side[l][s], choices = 0;
                    for (int k = 0; k < d->degree[b] && choices < bound; k++) {
                        int pose = arc_pose[y][back][d->mates[b][k]];
                        choices += arc_has(dom[y], pose);
                    }
                    if (choices < bound) bound = choices;
                }
                score += bound;
            }

        if (score < low) {
            best = x;
            low = score;
        }
    }
    return best;
}
static bool filter(const int *assigned, const int *parent, int depth, poses *domains, int *counts,
                   dd_gold_deductions *d)
{
    rejection = 2;
    if (!discovery_order) {
        if (!dd_gold_bridges_check(assigned, parent, d->base)) return false;
        if (!bridge_filter(assigned, parent, depth, domains, counts, d)) return false;
    }
    if (!depth) {
        init_frames();
        prepare_contacts(d);
        prepare_arcs(d);
        prepare_replies(d);
        prepare_corners(d);
        selection = d;
    }
    route_edges paths;
    if (discovery_order) {
        if (!physical_cycles(d, assigned, domains, counts)) return false;
    } else {
        if (d->base->loops) {
            if (!return_filter(assigned, domains, counts, &paths)) return false;
        } else {
            paths.outside = 0;
        }
        if (!arc_filter(d, assigned, parent, domains, counts, &paths)) return false;
    }
    if (!depth) return true;
    rejection = 3;
    if (!star_fixed(d, assigned, parent, domains, counts)) return false;
    return frontier_filter(d, assigned, parent, domains, counts, discovery_order ? NULL : &paths);
}
