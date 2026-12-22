#include "bridges.h"
typedef uint64_t side_set[DD_BRIDGE_WORDS];

static void mark(side_set row, int side)
{
    row[side / 64] |= UINT64_C(1) << (side % 64);
}

static bool contains(const side_set row, int side)
{
    return (row[side / 64] >> (side % 64)) & 1U;
}

/* Two printed segments are joined at each occupied offset. Closing a cycle
 * on this seam strands every other printed tile. This is a catalogue check
 * only. There is no path or connectivity state in the running search. */
static bool contract(const char *a, const char *b, int incoming, int component[6])
{
    /* Segment IDs are local to one piece. Contract B's existing connections
     * first, then join the two pieces at the physically reversed offsets. */
    static const int groups[DD_CLOSED][3] = {{3, 4, 5}, {3, 3, 5}, {3, 4, 3}, {3, 4, 4}, {3, 3, 3}};
    for (int i = 0; i < 3; ++i)
        component[i] = i;
    memcpy(component + 3, groups[incoming], sizeof(groups[0]));
    for (int i = 0; i < DD_SLOTS_PER_SIDE; ++i) {
        if (a[i] == '0') continue;
        int left = component[a[i] - '1'];
        int right = component[3 + b[DD_SLOTS_PER_SIDE - 1 - i] - '1'];
        if (left == right) return false;
        for (int j = 0; j < 6; ++j) {
            if (component[j] == right) component[j] = left;
        }
    }
    return true;
}

static int across(const char *a, const char *b, int incoming)
{
    int component[6];
    if (!contract(a, b, incoming, component)) return DD_CLOSED;
    if (component[0] == component[1]) return component[0] == component[2] ? DD_JOIN_ALL : 1;
    if (component[0] == component[2]) return 2;
    if (component[1] == component[2]) return 3;
    return DD_SEPARATE;
}

static bool closes_loop(const char *a, const char *b)
{
    int component[6];
    return !contract(a, b, DD_SEPARATE, component);
}

/* A side with a unique remaining partner reserves both sides, and
 * those two distinct physical triangles cannot share a second edge. */
static bool contacts(bool check_loops, side_set *mates, const dd_catalogue *catalogue, char *error,
                     size_t size)
{
    uint16_t masks[DD_BRIDGE_SIDES];
    int degree[DD_BRIDGE_SIDES] = {0};
    int sole[DD_BRIDGE_SIDES] = {0};
    bool reserved[DD_BRIDGE_SIDES] = {false};
    bool paired[DD_GOLD_TILE_COUNT][DD_GOLD_TILE_COUNT] = {{false}};
    int printed = 0;
    for (int i = 0; i < DD_GOLD_TILE_COUNT; ++i) {
        dd_tile tile;
        if (!dd_tile_parse(&tile, catalogue->entries[i].canonical, error, size)) return false;
        printed += tile.segment_count != 0;
        for (int s = 0; s < 3; ++s)
            masks[3 * i + s] = tile.occupancy[s];
    }
    for (int i = 0; i < DD_BRIDGE_SIDES; ++i) {
        uint16_t reverse = dd_tile_reverse_edge_mask(masks[i]);
        const char *a = catalogue->entries[i / 3].canonical + (i % 3) * DD_SLOTS_PER_SIDE;
        for (int j = i + 1; j < DD_BRIDGE_SIDES; ++j) {
            if (i / 3 == j / 3 || reverse != masks[j]) continue;
            const char *b = catalogue->entries[j / 3].canonical + (j % 3) * DD_SLOTS_PER_SIDE;
            if (check_loops && printed > 2 && closes_loop(a, b)) continue;
            mark(mates[i], j);
            mark(mates[j], i);
            ++degree[i];
            ++degree[j];
            sole[i] = j;
            sole[j] = i;
        }
    }
    for (int i = 0; i < DD_BRIDGE_SIDES; ++i) {
        if (degree[i] != 1) continue;
        int j = sole[i];
        reserved[i] = reserved[j] = true;
        paired[i / 3][j / 3] = paired[j / 3][i / 3] = true;
    }
    for (int i = 0; i < DD_BRIDGE_SIDES; ++i) {
        if (degree[i] == 1) continue;
        for (int j = 0; j < DD_BRIDGE_SIDES; ++j) {
            if (degree[j] != 1 && (reserved[i] || reserved[j] || paired[i / 3][j / 3])) {
                mates[i][j / 64] &= ~(UINT64_C(1) << (j % 64));
            }
        }
    }
    return true;
}

static int turn(int side, int direction)
{
    return 3 * (side / 3) + (side + 1 + direction) % 3;
}

static const char *printing(const dd_catalogue *cat, int side)
{
    return cat->entries[side / 3].canonical + (side % 3) * DD_SLOTS_PER_SIDE;
}

/* In a four-cell ring each tile turns +1 from the incoming side to
 * the outgoing side in one of the two traversal directions. Contract
 * the A--X seam. Number the two exposed sides in opposite orders so
 * that joining the other half only requires swapping sides. */
static bool half_pairing(dd_ring_half *half, const dd_catalogue *cat, int a, int x, int incoming)
{
    int group[6], first[6] = {0};
    if (!contract(printing(cat, turn(a, 0)), printing(cat, x), incoming, group)) return false;
    for (int side = 0; side < 2; ++side) {
        const char *edge = printing(cat, side ? turn(x, 0) : a);
        int pos = side * DD_HALF_SIDE;
        for (int i = 0; i < DD_SLOTS_PER_SIDE; ++i) {
            char digit = edge[side ? DD_SLOTS_PER_SIDE - 1 - i : i];
            if (digit == '0') continue;
            int id = group[3 * side + digit - '1'];
            if (first[id]) {
                half->to[first[id] - 1] = pos + 1;
                half->to[pos] = first[id];
            } else
                first[id] = pos + 1;
            ++pos;
        }
    }
    return true;
}

static void register_pairing(dd_gold_short_loops *loops, dd_ring_half *half)
{
    int k = 0;
    while (k < loops->types && memcmp(loops->patterns[k].to, half->to, sizeof(half->to)))
        ++k;
    if (k == loops->types && k < DD_RING_TYPES) loops->patterns[loops->types++] = *half;
    half->type = k;
}

static int opposite(int i)
{
    return i < DD_HALF_SIDE ? i + DD_HALF_SIDE : i - DD_HALF_SIDE;
}

static bool ring_closes(const dd_ring_half *a, const dd_ring_half *b)
{
    for (int start = 0; start < 2 * DD_HALF_SIDE; ++start) {
        int i = start;
        while (a->to[i]) {
            int j = opposite(a->to[i] - 1);
            if (!b->to[j]) break;
            i = opposite(b->to[j] - 1);
            if (i == start) return true;
        }
    }
    return false;
}

bool dd_gold_ring_cycle(const dd_gold_short_loops *loops, int a, int x, int y, int b)
{
    const dd_ring_half *left = &loops->half[a][x], *right = &loops->half[y][b];
    if (left->type == DD_RING_TYPES || right->type == DD_RING_TYPES) return ring_closes(left, right);
    return loops->forbidden[left->type][right->type];
}

/* Each pair exposes two sides. A port on the right joins the next pair's
 * left port of the same rank and vice versa. Together the two matchings
 * form paths and cycles. A walk that returns to its start proves a cycle.
 * A cycle can touch just two of the pairs, so try all three starts. */
static bool six_closes(const dd_ring_half *a, const dd_ring_half *b, const dd_ring_half *c)
{
    const dd_ring_half *pair[3] = {a, b, c};
    for (int start = 0; start < 3; ++start) {
        for (int port = 0; port < 2 * DD_HALF_SIDE; ++port) {
            int p = start, i = port;
            while (pair[p]->to[i]) {
                int end = pair[p]->to[i] - 1;
                p = (p + (end < DD_HALF_SIDE ? 2 : 1)) % 3;
                i = opposite(end);
                if (p == start && i == port) return true;
            }
        }
    }
    return false;
}

static void forbid(dd_gold_short_loops *loops, int a, int b, int c)
{
    loops->blocked[a][b][c / 64] |= UINT64_C(1) << (c % 64);
}

void dd_gold_enable_six(dd_gold_short_loops *loops)
{
    /* A six-tile component might be the entire answer on a sparse fixture. */
    if (!loops || loops->printed <= 6) return;
    loops->six_enabled = true;
    const dd_ring_half *patterns = loops->patterns;
    for (int a = 0; a < loops->types; ++a) {
        for (int b = a; b < loops->types; ++b) {
            for (int c = a; c < loops->types; ++c) {
                if (!six_closes(patterns + a, patterns + b, patterns + c)) continue;
                /* Cyclic permutations preserve the physical winding. */
                forbid(loops, a, b, c);
                forbid(loops, b, c, a);
                forbid(loops, c, a, b);
            }
        }
    }
}

static bool triple_cycle(const dd_gold_short_loops *loops, const dd_ring_half *a, const dd_ring_half *b,
                         const dd_ring_half *c)
{
    if (a->type == DD_RING_TYPES || b->type == DD_RING_TYPES || c->type == DD_RING_TYPES)
        return six_closes(a, b, c);
    return (loops->blocked[a->type][b->type][c->type / 64] >> (c->type % 64)) & 1U;
}

bool dd_gold_six_cycle(const dd_gold_short_loops *loops, const int side[6])
{
    return triple_cycle(loops, &loops->half[side[0]][side[1]], &loops->half[side[2]][side[3]],
                        &loops->half[side[4]][side[5]]);
}

/* Rotate the ring so X, the tile touching the leaf, is second in A--X.
 * A single external tile can only affect the ring by connecting segments
 * of X. Contract that connection first. The two exposed cuts are unchanged.
 * Register the new pairings before building the six-ring conflict table. */
bool dd_gold_prepare_attached(dd_gold_bridges *table, const dd_catalogue *catalogue)
{
    dd_gold_short_loops *loops = table->loops;
    if (!loops || loops->printed <= 7 || loops->rows == DD_BRIDGE_SIDES) return true;
    loops->attached = calloc(loops->rows - DD_BRIDGE_SIDES, sizeof(*loops->attached));
    if (!loops->attached) return false;
    for (int x = 0; x < DD_BRIDGE_SIDES; ++x) {
        for (int link = 1; link <= DD_JOIN_ALL; ++link) {
            if (!(loops->returns[x] & (1U << link))) continue;
            int row = loops->row[x][link] - DD_BRIDGE_SIDES;
            for (int a = 0; a < DD_BRIDGE_SIDES; ++a) {
                if (!contains(table->mates[turn(a, 0)], x)) continue;
                dd_ring_half *half = &loops->attached[row][a];
                if (half_pairing(half, catalogue, a, x, link))
                    register_pairing(loops, half);
                else
                    half->type = DD_RING_CLOSED;
            }
        }
    }
    return true;
}

bool dd_gold_attached_cycle(const dd_gold_short_loops *loops, const int side[6], int center, int link)
{
    int row = loops->row[side[center]][link] - DD_BRIDGE_SIDES;
    const dd_ring_half *a = &loops->attached[row][side[(center + 5) % 6]];
    if (a->type == DD_RING_CLOSED) return true;
    return triple_cycle(loops, a, &loops->half[side[(center + 1) % 6]][side[(center + 2) % 6]],
                        &loops->half[side[(center + 3) % 6]][side[(center + 4) % 6]]);
}

static void build_links(dd_gold_short_loops *loops, const dd_catalogue *catalogue, side_set *mates)
{
    dd_ring_half *patterns = loops->patterns;
    memset(loops, 0, sizeof(*loops));
    loops->types = 1; /* zero means no connections */
    loops->rows = DD_BRIDGE_SIDES;
    for (int x = 0; x < DD_BRIDGE_SIDES; ++x) {
        loops->row[x][DD_SEPARATE] = x;
        const char *center = printing(catalogue, x);
        for (int a = 0; a < DD_BRIDGE_SIDES; ++a) {
            if (!contains(mates[x], a)) continue;
            const char *leaf = printing(catalogue, a);
            int incoming_side = turn(x, 1);
            dd_ring_half *half = &loops->half[incoming_side][a];
            half_pairing(half, catalogue, incoming_side, a, DD_SEPARATE);
            register_pairing(loops, half);
            for (int link = 0; link < DD_CLOSED; ++link)
                loops->across[x][a][link] = across(center, leaf, link);
            int incoming = loops->across[x][a][DD_SEPARATE];
            /* Contacts already exclude every two-piece cycle. Allocate
             * additional inventory rows only for reachable connections. */
            if (incoming) {
                loops->returns[turn(x, 0)] |= 1U << incoming;
                for (int t = 0; t < 2; ++t) {
                    uint16_t *row = &loops->row[turn(x, t)][incoming];
                    if (!*row) *row = loops->rows++;
                }
            }
            for (int link = 0; link < DD_CLOSED; ++link) {
                if (dd_join_links(link, incoming) != DD_CLOSED) mark(loops->last[link][x], a);
            }
        }
    }
    for (int i = 0; i < loops->types; ++i)
        for (int j = 0; j < loops->types; ++j)
            loops->forbidden[i][j] = ring_closes(&patterns[i], &patterns[j]);
}

/* A-X-Y-B. The two turns are measured from the outer side towards
 * the middle seam at BOTH X and Y. A physical rotation preserves them.
 * Expand A->X->Y then add all B sides in parallel, excluding A, X and Y. */
static void enumerate(dd_gold_bridges *table, side_set *mates)
{
    side_set other[DD_GOLD_TILE_COUNT] = {{0}};
    for (int i = 0; i < DD_GOLD_TILE_COUNT; ++i) {
        for (int j = 0; j < DD_BRIDGE_SIDES; ++j) {
            if (i != j / 3) mark(other[i], j);
        }
    }
    for (int a = 0; a < DD_BRIDGE_SIDES; ++a) {
        for (int x = 0; x < DD_BRIDGE_SIDES; ++x) {
            if (!contains(mates[a], x)) continue;
            const dd_gold_short_loops *loops = table->loops;
            int incoming = loops ? loops->across[x][a][DD_SEPARATE] : DD_SEPARATE;
            for (int tx = 0; tx < 2; ++tx) {
                int mid_x = turn(x, tx);
                const uint64_t *middle = mates[mid_x];
                for (int w = 0; w < DD_BRIDGE_WORDS; ++w) {
                    uint64_t bits = middle[w] & other[a / 3][w];
                    while (bits) {
                        int y = 64 * w + __builtin_ctzll(bits);
                        bits &= bits - 1;
                        int link = loops ? loops->across[y][mid_x][incoming] : DD_SEPARATE;
                        if (link == DD_CLOSED) continue;
                        for (int ty = 0; ty < 2; ++ty) {
                            // Invert the turn from B's side on Y to the middle seam.
                            int outer = turn(y, 1 - ty);
                            const uint64_t *last = loops ? loops->last[link][outer] : mates[outer];
                            uint64_t *out = table->possible[2 * tx + ty][a];
                            for (int k = 0; k < DD_BRIDGE_WORDS; ++k) {
                                // Adjacent distinctness (including Y != B) is in mates.
                                out[k] |= last[k] & other[a / 3][k] & other[x / 3][k];
                            }
                        }
                    }
                }
            }
        }
    }
}

static bool paths(dd_gold_bridges *table)
{
    int next[DD_GOLD_TILE_COUNT][3], back[DD_GOLD_TILE_COUNT][3], parity[DD_GOLD_TILE_COUNT];
    for (int i = 0; i < DD_GOLD_TILE_COUNT; ++i) {
        int f = i / DD_TILES_PER_FACET, r, c;
        if (!dd_gold_row_col_from_index(i % DD_TILES_PER_FACET, &r, &c)) return false;
        parity[i] = dd_gold_required_parity(f, c);
        for (int s = 0; s < 3; ++s) {
            dd_gold_edge_mate m;
            if (!dd_gold_edge_mate_for(f, r, c, s, &m) || m.is_boundary) return false;
            next[i][s] = m.neighbor.facet * DD_TILES_PER_FACET +
                         dd_gold_local_index(m.neighbor.row, m.neighbor.col);
            back[i][s] = m.neighbor_side;
        }
    }
    for (int a = 0; a < DD_GOLD_TILE_COUNT; ++a) {
        int count = 0;
        for (int s = 0; s < 3; ++s) {
            int x = next[a][s];
            for (int u = 0; u < 3; ++u) {
                if (u == back[a][s]) continue;
                int y = next[x][u];
                int tx = (dd_tile_canonical_side(parity[x], u) -
                          dd_tile_canonical_side(parity[x], back[a][s]) + 3) %
                             3 -
                         1;
                for (int v = 0; v < 3; ++v) {
                    if (v == back[x][u]) continue;
                    int b = next[y][v];
                    int ty = (dd_tile_canonical_side(parity[y], back[x][u]) -
                              dd_tile_canonical_side(parity[y], v) + 3) %
                                 3 -
                             1;
                    if (b == a || tx < 0 || ty < 0) return false;
                    table->paths[a][count++] = (dd_bridge_path){b, s, back[y][v], 2 * tx + ty};
                }
            }
        }
        if (count != DD_BRIDGE_PATHS) return false;
    }
    return true;
}

bool dd_gold_bridges_init_with_loops(dd_gold_bridges *table, const dd_catalogue *catalogue,
                                     dd_gold_short_loops *loops, char *error, size_t error_capacity)
{
    memset(table, 0, sizeof(*table));
    if (catalogue->count != DD_GOLD_TILE_COUNT || !paths(table)) {
        snprintf(error, error_capacity, "bridge pruning requires the full Gold geometry and catalogue");
        return false;
    }
    if (!contacts(loops != NULL, table->mates, catalogue, error, error_capacity)) return false;
    /* With four or fewer printed tiles a local loop could be the final one. */
    if (loops) {
        int printed = 0;
        for (int i = 0; i < DD_GOLD_TILE_COUNT; ++i)
            printed += strspn(catalogue->entries[i].canonical, "0") < DD_TILE_SLOTS;
        if (printed > 4) {
            build_links(loops, catalogue, table->mates);
            loops->printed = printed;
            table->loops = loops;
        }
    }
    enumerate(table, table->mates);
    for (int i = 0; i < DD_GOLD_TILE_COUNT * DD_TILE_ORIENTATIONS; ++i) {
        for (int s = 0; s < 3; ++s) {
            table->side[i][s] =
                3 * (i / DD_TILE_ORIENTATIONS) + dd_tile_canonical_side(i % DD_TILE_ORIENTATIONS, s);
        }
    }
    return true;
}

bool dd_gold_bridges_check(const int *assigned, const int *parent, void *user)
{
    dd_gold_bridges *table = user;
    for (int i = 0; i < DD_GOLD_TILE_COUNT; ++i) {
        if (assigned[i] < 0 || (parent && parent[i] >= 0)) continue;
        const uint16_t *from = table->side[assigned[i]];
        for (int j = 0; j < DD_BRIDGE_PATHS; ++j) {
            dd_bridge_path p = table->paths[i][j];
            int end = assigned[p.end];
            if (end < 0) continue;
            int a = from[p.first_side], b = table->side[end][p.last_side];
            if (!contains(table->possible[p.turns][a], b)) {
                ++table->rejected;
                return false;
            }
        }
    }
    return true;
}
