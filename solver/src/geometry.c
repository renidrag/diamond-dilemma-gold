#include "geometry.h"
#include <stdarg.h>
static const int dd_row_widths[DD_FACET_ROWS] = {7, 5, 3, 1};

int dd_row_width(int row)
{
    if (row < 0 || row >= DD_FACET_ROWS) {
        return -1;
    }

    return dd_row_widths[row];
}

static bool dd_gold_is_upper(int facet)
{
    return facet >= 0 && facet < DD_HALF_FACES;
}

int dd_gold_cell_parity(int facet, int col)
{
    if (facet < 0 || facet >= DD_GOLD_FACETS || col < 0 || col >= DD_MAX_ROW_WIDTH) {
        return -1;
    }

    return col & 1;
}

int dd_gold_required_parity(int facet, int col)
{
    const int pointing = dd_gold_cell_parity(facet, col);

    if (pointing < 0) {
        return -1;
    }

    /* Lower columns run in the opposite direction when viewed from outside.
     * Keep cell neighbours unchanged, but reverse the permitted side-map
     * parity so canonical tile sides remain clockwise on both halves. */
    return pointing ^ (dd_gold_is_upper(facet) ? 0 : 1);
}

bool dd_gold_coord_valid(int facet, int row, int col)
{
    const int width = dd_row_width(row);

    if (facet < 0 || facet >= DD_GOLD_FACETS) {
        return false;
    }

    if (width < 0) {
        return false;
    }

    return col >= 0 && col < width;
}

int dd_gold_local_index(int row, int col)
{
    int index = 0;
    int scan_row = 0;

    if (dd_row_width(row) < 0 || col < 0 || col >= dd_row_width(row)) {
        return -1;
    }

    for (scan_row = 0; scan_row < row; ++scan_row) {
        index += dd_row_width(scan_row);
    }

    return index + col;
}

bool dd_gold_row_col_from_index(int index, int *row, int *col)
{
    int scan_row = 0;

    if (index < 0 || index >= DD_TILES_PER_FACET || row == NULL || col == NULL) {
        return false;
    }

    for (scan_row = 0; scan_row < DD_FACET_ROWS; ++scan_row) {
        const int width = dd_row_width(scan_row);

        if (index < width) {
            *row = scan_row;
            *col = index;
            return true;
        }

        index -= width;
    }

    return false;
}

int dd_gold_next_facet(int facet)
{
    if (facet < 0 || facet >= DD_GOLD_FACETS) {
        return -1;
    }

    if (dd_gold_is_upper(facet)) {
        return (facet + 1) % DD_HALF_FACES;
    }

    return DD_HALF_FACES + ((facet - DD_HALF_FACES + 1) % DD_HALF_FACES);
}

int dd_gold_prev_facet(int facet)
{
    if (facet < 0 || facet >= DD_GOLD_FACETS) {
        return -1;
    }

    if (dd_gold_is_upper(facet)) {
        return (facet + DD_HALF_FACES - 1) % DD_HALF_FACES;
    }

    return DD_HALF_FACES + ((facet - DD_HALF_FACES + DD_HALF_FACES - 1) % DD_HALF_FACES);
}

int dd_gold_partner_facet(int facet)
{
    static const int partner_table[DD_GOLD_FACETS] = {5, 6, 7, 8, 9, 0, 1, 2, 3, 4};

    if (facet < 0 || facet >= DD_GOLD_FACETS) {
        return -1;
    }

    return partner_table[facet];
}

int dd_gold_equator_col(int col)
{
    if (col < 0 || col >= DD_MAX_ROW_WIDTH) {
        return -1;
    }

    return col;
}

bool dd_gold_vertical_partner(int facet, int row, int col, dd_gold_coord *neighbor)
{
    const int parity = dd_gold_cell_parity(facet, col);

    if (neighbor == NULL || !dd_gold_coord_valid(facet, row, col) || parity < 0) {
        return false;
    }

    if (parity == DD_PARITY_UP) {
        neighbor->facet = facet;
        neighbor->row = row - 1;
        neighbor->col = col + 1;
    } else {
        neighbor->facet = facet;
        neighbor->row = row + 1;
        neighbor->col = col - 1;
    }

    return dd_gold_coord_valid(neighbor->facet, neighbor->row, neighbor->col);
}

bool dd_gold_equator_partner(int facet, int row, int col, dd_gold_coord *neighbor)
{
    const int parity = dd_gold_cell_parity(facet, col);

    if (neighbor == NULL || !dd_gold_coord_valid(facet, row, col) || row != 0 || parity < 0) {
        return false;
    }

    if (parity != DD_PARITY_UP) {
        return false;
    }

    neighbor->facet = dd_gold_partner_facet(facet);
    neighbor->row = 0;
    neighbor->col = dd_gold_equator_col(col);
    return dd_gold_coord_valid(neighbor->facet, neighbor->row, neighbor->col);
}

bool dd_gold_a_edge_mate(int facet, int row, int col, dd_gold_coord *neighbor)
{
    if (dd_gold_equator_partner(facet, row, col, neighbor)) {
        return true;
    }

    return dd_gold_vertical_partner(facet, row, col, neighbor);
}

bool dd_gold_edge_mate_for(int facet, int row, int col, int side, dd_gold_edge_mate *mate)
{
    const int width = dd_row_width(row);

    if (mate == NULL || !dd_gold_coord_valid(facet, row, col) || side < 0 || side >= DD_TILE_SIDES ||
        width < 0) {
        return false;
    }

    mate->local_side = side;
    mate->neighbor.facet = -1;
    mate->neighbor.row = -1;
    mate->neighbor.col = -1;
    mate->neighbor_side = -1;
    mate->is_boundary = false;

    switch (side) {
    case DD_SIDE_A:
        if (!dd_gold_a_edge_mate(facet, row, col, &mate->neighbor)) {
            return false;
        }
        mate->neighbor_side = DD_SIDE_A;
        return true;

    case DD_SIDE_B:
        mate->neighbor.facet = (col == 0) ? dd_gold_prev_facet(facet) : facet;
        mate->neighbor.row = row;
        mate->neighbor.col = (col == 0) ? (width - 1) : (col - 1);
        mate->neighbor_side = DD_SIDE_C;
        return dd_gold_coord_valid(mate->neighbor.facet, mate->neighbor.row, mate->neighbor.col);

    case DD_SIDE_C:
        mate->neighbor.facet = (col == width - 1) ? dd_gold_next_facet(facet) : facet;
        mate->neighbor.row = row;
        mate->neighbor.col = (col == width - 1) ? 0 : (col + 1);
        mate->neighbor_side = DD_SIDE_B;
        return dd_gold_coord_valid(mate->neighbor.facet, mate->neighbor.row, mate->neighbor.col);
    }

    return false;
}

static void dd_set_error(char *error, size_t error_capacity, const char *format, ...)
{
    va_list args;

    if (error == NULL || error_capacity == 0U) {
        return;
    }

    va_start(args, format);
    vsnprintf(error, error_capacity, format, args);
    va_end(args);
}

static bool dd_orientation_valid(int orientation)
{
    return orientation >= 0 && orientation < DD_TILE_ORIENTATIONS;
}

int dd_tile_slot_index(int side, int offset)
{
    if (side < 0 || side >= DD_TILE_SIDES || offset < 0 || offset >= DD_SLOTS_PER_SIDE) {
        return -1;
    }

    return side * DD_SLOTS_PER_SIDE + offset;
}

int dd_tile_slot_side(int slot)
{
    if (slot < 0 || slot >= DD_TILE_SLOTS) {
        return -1;
    }

    return slot / DD_SLOTS_PER_SIDE;
}

int dd_tile_slot_offset(int slot)
{
    if (slot < 0 || slot >= DD_TILE_SLOTS) {
        return -1;
    }

    return slot % DD_SLOTS_PER_SIDE;
}

bool dd_tile_parse(dd_tile *tile, const char *canonical, char *error, size_t error_capacity)
{
    int digit_counts[DD_TILE_MAX_SEGMENTS] = {0, 0, 0};
    int first_slot[DD_TILE_MAX_SEGMENTS] = {-1, -1, -1};
    size_t length = 0;
    int slot = 0;
    int segment = 0;

    if (tile == NULL || canonical == NULL) {
        dd_set_error(error, error_capacity, "tile parse requires non-null pointers");
        return false;
    }

    length = strlen(canonical);
    if (length != DD_TILE_SLOTS) {
        dd_set_error(error, error_capacity, "expected %d characters, got %zu", DD_TILE_SLOTS, length);
        return false;
    }

    memset(tile, 0, sizeof(*tile));
    memcpy(tile->canonical, canonical, DD_TILE_SLOTS + 1U);

    for (slot = 0; slot < DD_TILE_SLOTS; ++slot) {
        const char digit = canonical[slot];
        const int side = dd_tile_slot_side(slot);
        const int offset = dd_tile_slot_offset(slot);

        if (digit < '0' || digit > '3') {
            dd_set_error(error, error_capacity, "invalid character '%c' at slot %d", digit, slot);
            return false;
        }

        if (digit == '0') {
            continue;
        }

        tile->occupancy[side] |= (uint16_t)(1U << offset);

        ++digit_counts[digit - '1'];
        if (digit_counts[digit - '1'] == 1) {
            first_slot[digit - '1'] = slot;
        } else if (digit_counts[digit - '1'] > 2) {
            dd_set_error(error, error_capacity, "digit '%c' appears more than twice", digit);
            return false;
        }
    }

    for (segment = 0; segment < DD_TILE_MAX_SEGMENTS; ++segment) {
        if (digit_counts[segment] == 0) {
            continue;
        }

        if (digit_counts[segment] != 2) {
            dd_set_error(error, error_capacity, "digit '%c' appears %d times", (char)('1' + segment),
                         digit_counts[segment]);
            return false;
        }
    }

    for (segment = 0; segment < DD_TILE_MAX_SEGMENTS; ++segment) {
        int second_slot = -1;

        if (digit_counts[segment] == 0) {
            continue;
        }

        for (slot = first_slot[segment] + 1; slot < DD_TILE_SLOTS; ++slot) {
            if (canonical[slot] == (char)('1' + segment)) {
                second_slot = slot;
                break;
            }
        }

        if (second_slot < 0) {
            dd_set_error(error, error_capacity, "digit '%c' is missing its second slot",
                         (char)('1' + segment));
            return false;
        }

        tile->segments[tile->segment_count].digit = (uint8_t)('1' + segment);
        tile->segments[tile->segment_count].slot_a = (uint8_t)first_slot[segment];
        tile->segments[tile->segment_count].slot_b = (uint8_t)second_slot;
        ++tile->segment_count;
    }

    return true;
}

int dd_tile_canonical_side(int orientation, int local_side)
{
    static const int orientation_sides[DD_TILE_ORIENTATIONS][DD_TILE_SIDES] = {
        {DD_SIDE_A, DD_SIDE_B, DD_SIDE_C}, {DD_SIDE_C, DD_SIDE_B, DD_SIDE_A},
        {DD_SIDE_B, DD_SIDE_C, DD_SIDE_A}, {DD_SIDE_A, DD_SIDE_C, DD_SIDE_B},
        {DD_SIDE_C, DD_SIDE_A, DD_SIDE_B}, {DD_SIDE_B, DD_SIDE_A, DD_SIDE_C}};

    if (!dd_orientation_valid(orientation) || local_side < 0 || local_side >= DD_TILE_SIDES) {
        return -1;
    }

    return orientation_sides[orientation][local_side];
}

int dd_tile_local_side_for_canonical(int orientation, int canonical_side)
{
    int local_side = 0;

    if (!dd_orientation_valid(orientation) || canonical_side < 0 || canonical_side >= DD_TILE_SIDES) {
        return -1;
    }

    for (local_side = 0; local_side < DD_TILE_SIDES; ++local_side) {
        if (dd_tile_canonical_side(orientation, local_side) == canonical_side) {
            return local_side;
        }
    }

    return -1;
}

uint16_t dd_tile_reverse_edge_mask(uint16_t mask)
{
    uint16_t reversed = 0;
    int offset = 0;

    for (offset = 0; offset < DD_SLOTS_PER_SIDE; ++offset) {
        if (((mask >> offset) & 1U) != 0U) {
            reversed |= (uint16_t)(1U << (DD_SLOTS_PER_SIDE - 1 - offset));
        }
    }

    return reversed;
}
