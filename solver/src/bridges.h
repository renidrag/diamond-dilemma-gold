#pragma once
#include "geometry.h"
/* The table indexes physical sides, not reflected poses or printed digits. */
enum {
    DD_BRIDGE_SIDES = DD_GOLD_TILE_COUNT * DD_TILE_SIDES,
    DD_BRIDGE_WORDS = (DD_BRIDGE_SIDES + 63) / 64,
    DD_BRIDGE_PATHS = 3 * 2 * 2
};

typedef struct {
    uint8_t end, first_side, last_side, turns;
} dd_bridge_path;

/* Equivalence classes of the three segments on a tile after contracting
 * the path on a neighbouring tile. 1, 2 and 3 join a single pair. */
enum { DD_SEPARATE = 0, DD_JOIN_ALL = 4, DD_CLOSED = 5 };
/* The commercial catalogue has at most three ports per side. There are
 * 76 partial matchings on six ports. Retain the full pairing for larger
 * synthetic catalogues too, with a cache for the first 76 patterns. */
enum { DD_HALF_SIDE = 2 * DD_TILE_MAX_SEGMENTS, DD_RING_TYPES = 76, DD_RING_CLOSED = UINT8_MAX };
typedef struct {
    uint8_t to[2 * DD_HALF_SIDE], type;
} dd_ring_half;

typedef struct {
    uint8_t cell[6], in[6], leaf[6], leaf_in[6];
} dd_six_path;

typedef struct {
    uint8_t across[DD_BRIDGE_SIDES][DD_BRIDGE_SIDES][DD_CLOSED];
    uint64_t last[DD_CLOSED][DD_BRIDGE_SIDES][DD_BRIDGE_WORDS];
    uint16_t row[DD_BRIDGE_SIDES][DD_CLOSED];
    int rows;
    dd_ring_half half[DD_BRIDGE_SIDES][DD_BRIDGE_SIDES];
    /* Extra rows use the same (incoming side, return link) IDs as inventory. */
    dd_ring_half (*attached)[DD_BRIDGE_SIDES];
    uint8_t returns[DD_BRIDGE_SIDES];
    dd_ring_half patterns[DD_RING_TYPES];
    bool forbidden[DD_RING_TYPES][DD_RING_TYPES];
    int types;
    int printed;
    bool six_enabled;
    uint64_t blocked[DD_RING_TYPES][DD_RING_TYPES][(DD_RING_TYPES + 63) / 64];
    dd_six_path six[DD_GOLD_TILE_COUNT][3];
    uint8_t six_count[DD_GOLD_TILE_COUNT];
} dd_gold_short_loops;

bool dd_gold_ring_cycle(const dd_gold_short_loops *loops, int a, int x, int y, int b);
void dd_gold_enable_six(dd_gold_short_loops *loops);
bool dd_gold_six_cycle(const dd_gold_short_loops *loops, const int side[6]);
/* The caller supplies a nonempty return from the centre's outside seam. */
bool dd_gold_attached_cycle(const dd_gold_short_loops *loops, const int side[6], int center, int link);

/* Two forests on the same three vertices. A repeated connection, or
 * any connection added to a spanning tree, closes a printed component. */
static inline int dd_join_links(int a, int b)
{
    if (!a) return b;
    if (!b) return a;
    if (a == b || a >= DD_JOIN_ALL || b >= DD_JOIN_ALL) return DD_CLOSED;
    return DD_JOIN_ALL;
}

typedef struct {
    dd_gold_short_loops *loops;
    uint64_t possible[4][DD_BRIDGE_SIDES][DD_BRIDGE_WORDS];
    uint64_t mates[DD_BRIDGE_SIDES][DD_BRIDGE_WORDS];
    uint16_t side[DD_GOLD_TILE_COUNT * DD_TILE_ORIENTATIONS][DD_TILE_SIDES];
    dd_bridge_path paths[DD_GOLD_TILE_COUNT][DD_BRIDGE_PATHS];
    unsigned long long rejected;
    unsigned long long local_removed, local_rejected;
    unsigned long long six_removed, six_rejected;
    unsigned long long attached_removed, attached_rejected;
} dd_gold_bridges;

/* Call once before dd_gold_enable_six. The owner frees loops->attached. */
bool dd_gold_prepare_attached(dd_gold_bridges *table, const dd_catalogue *catalogue);
bool dd_gold_bridges_init_with_loops(dd_gold_bridges *table, const dd_catalogue *catalogue,
                                     dd_gold_short_loops *loops, char *error, size_t error_capacity);
bool dd_gold_bridges_check(const int *assigned, const int *parent, void *user);
