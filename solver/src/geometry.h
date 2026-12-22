#pragma once
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { DD_HALF_FACES = 5, DD_SEARCH_MAX_LITERALS = 960, DD_SEARCH_MAX_LITERAL_WORDS = 15 };
enum {
    DD_TILE_SIDES = 3,
    DD_SLOTS_PER_SIDE = 11,
    DD_TILE_SLOTS = 33,
    DD_TILE_MAX_SEGMENTS = 3,
    DD_TILE_ORIENTATIONS = 6,
    DD_GOLD_FACETS = 10,
    DD_FACET_ROWS = 4,
    DD_MAX_ROW_WIDTH = 7,
    DD_TILES_PER_FACET = 16,

    DD_GOLD_TILE_COUNT = 160
};

enum { DD_SIDE_A = 0, DD_SIDE_B = 1, DD_SIDE_C = 2 };

enum { DD_PARITY_UP = 0, DD_PARITY_DOWN = 1 };

int dd_row_width(int row);

typedef struct {
    int label;
    char canonical[DD_TILE_SLOTS + 1];
} dd_catalogue_entry;

typedef struct {
    size_t count;
    dd_catalogue_entry entries[DD_GOLD_TILE_COUNT];

} dd_catalogue;
typedef struct {
    uint8_t digit;
    uint8_t slot_a;
    uint8_t slot_b;
} dd_tile_segment;

typedef struct {
    char canonical[DD_TILE_SLOTS + 1];
    uint16_t occupancy[DD_TILE_SIDES];
    int segment_count;
    dd_tile_segment segments[DD_TILE_MAX_SEGMENTS];
} dd_tile;

bool dd_tile_parse(dd_tile *tile, const char *canonical, char *error, size_t error_capacity);

int dd_tile_canonical_side(int orientation, int local_side);
int dd_tile_local_side_for_canonical(int orientation, int canonical_side);

int dd_tile_slot_index(int side, int offset);
int dd_tile_slot_side(int slot);
int dd_tile_slot_offset(int slot);

uint16_t dd_tile_reverse_edge_mask(uint16_t mask);
typedef struct {
    int facet;
    int row;
    int col;
} dd_gold_coord;

typedef struct {
    dd_gold_coord neighbor;
    int local_side;
    int neighbor_side;
    bool is_boundary;
} dd_gold_edge_mate;

/* Pointing direction in the stored row/column chart; used only for geometry. */
int dd_gold_cell_parity(int facet, int col);
/* Legal dd_tile orientation parity for a front-facing physical tile. */
int dd_gold_required_parity(int facet, int col);
bool dd_gold_coord_valid(int facet, int row, int col);
int dd_gold_local_index(int row, int col);
bool dd_gold_row_col_from_index(int index, int *row, int *col);

int dd_gold_next_facet(int facet);
int dd_gold_prev_facet(int facet);
int dd_gold_partner_facet(int facet);
int dd_gold_equator_col(int col);

bool dd_gold_vertical_partner(int facet, int row, int col, dd_gold_coord *neighbor);
bool dd_gold_equator_partner(int facet, int row, int col, dd_gold_coord *neighbor);
bool dd_gold_a_edge_mate(int facet, int row, int col, dd_gold_coord *neighbor);
bool dd_gold_edge_mate_for(int facet, int row, int col, int side, dd_gold_edge_mate *mate);
