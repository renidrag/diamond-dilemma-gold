/* CPU search of the commercial Gold puzzle. One process per independent
 * worker. Each slice replays its own prefix, with an exact check of the
 * post-filter fingerprint at the boundary. Full boards go to the Python
 * reader for an independent seam and circuit check before being counted. */
#include "deductions.h"
#include <errno.h>

typedef struct {
    int placed;
    int piece[CELLS]; /* 6 * (label - 1) + orientation, or -1 */
    int count[CELLS];
    poses domain[CELLS]; /* one bit per possible placement */
} Board;

static Board stack[CELLS + 1];
static dd_gold_deductions *rules;
static dd_gold_bridges bridges;
static dd_gold_short_loops loops;
static poses compatible[3][3][960];
static int parity[CELLS];

static unsigned prefix_length, prefix[CELLS], seats[CELLS], moves[CELLS];
static uint64_t expected, budget, visits, trials, fingerprint, deferred, complete;
static int reached;
static FILE *trace;

static void fail(const char *message)
{
    fprintf(stderr, "search: %s\n", message);
    exit(1);
}

static void prepare(const char *catalogue, const char *table, bool historical, bool edge_only)
{
    dd_catalogue cat = {.count = CELLS};
    uint16_t masks[960][3];
    char error[256] = {0};
    FILE *in = fopen(catalogue, "r");
    if (!in) fail("cannot read catalogue");
    for (int i = 0; i < CELLS; ++i) {
        dd_tile tile;
        int label;
        if (fscanf(in, "%d %33s", &label, cat.entries[i].canonical) != 2 || label != i + 1 ||
            !dd_tile_parse(&tile, cat.entries[i].canonical, error, sizeof error) || !tile.segment_count)
            fail("invalid Gold tile");
        cat.entries[i].label = label;
        for (int r = 0; r < 6; ++r)
            for (int j = 0; j < 3; ++j)
                masks[6 * i + r][j] = tile.occupancy[dd_tile_canonical_side(r, j)];
    }
    char extra;
    if (fscanf(in, " %c", &extra) != EOF || ferror(in) || fclose(in)) fail("catalogue length");
    in = fopen(table, "rb");
    if (!in) fail("cannot read corner tables");
    read_lookup(in, historical);
    if (fclose(in)) fail("table read error");

    /* Occupancy alone decides whether two printed edges align. Distinct
     * labels and any closed paths are dealt with separately. */
    for (int i = 0; i < 3; ++i)
        for (int p = 0; p < 960; ++p) {
            uint16_t need = dd_tile_reverse_edge_mask(masks[p][i]);
            for (int j = 0; j < 3; ++j)
                for (int q = 0; q < 960; ++q)
                    if (masks[q][j] == need) compatible[i][j][p][q / 64] |= unit(q % 64);
        }
    init_routes(&cat);
    if (discovery_order) prepare_segments(&cat);
    if (!dd_gold_bridges_init_with_loops(&bridges, &cat, edge_only ? NULL : &loops, error,
                                         sizeof error))
        fail(error);
    if (!edge_only) {
        if (!dd_gold_prepare_attached(&bridges, &cat)) fail("short loops");
        dd_gold_enable_six(&loops);
    }
    rules = dd_gold_deductions_create(&bridges, true, error, sizeof error);
    if (!rules) fail(error);
    Board *root = stack;
    for (int x = 0; x < CELLS; ++x) {
        int r, c;
        if (!dd_gold_row_col_from_index(x % 16, &r, &c)) abort();
        parity[x] = dd_gold_required_parity(x / 16, c);
        root->piece[x] = -1;
        root->count[x] = 480;
        for (int w = 0; w < 15; ++w)
            root->domain[x][w] = UINT64_C(0x5555555555555555) << parity[x];
    }
    if (!filter(root->piece, NULL, 0, root->domain, root->count, rules)) fail("empty root");
    for (int x = 0; x < CELLS; ++x)
        if (root->count[x] != 480) fail("opening coverage");
}

/* Making a choice removes every turn of that tile from every other seat.
 * Its six bits may straddle two adjacent words. */
static bool place(Board *b, int x, int p)
{
    if (b->piece[x] >= 0 || !(b->domain[x][p / 64] & unit(p % 64))) return false;
    b->piece[x] = p;
    ++b->placed;
    memset(b->domain[x], 0, sizeof(poses));
    b->domain[x][p / 64] = unit(p % 64);
    b->count[x] = 1;
    const int base = p - p % 6, word = base / 64, shift = base % 64;
    const uint64_t mask = UINT64_C(63) << shift;
    for (int y = 0; y < CELLS; ++y) {
        if (b->piece[y] >= 0) continue;
        uint64_t *v = b->domain[y] + word;
        b->count[y] -= __builtin_popcountll(*v & mask);
        *v &= ~mask;
        if (shift > 58) {
            uint64_t high = UINT64_C(63) >> (64 - shift);
            b->count[y] -= __builtin_popcountll(v[1] & high);
            v[1] &= ~high;
        }
        if (!b->count[y]) return false;
    }
    for (int side = 0; side < 3; ++side) {
        int y = rules->neighbor[x][side], back = rules->back[x][side];
        const uint64_t *allows = compatible[side][back][p];
        int n = 0;
        for (int w = 0; w < 15; ++w)
            n += __builtin_popcountll(b->domain[y][w] &= allows[w]);
        if (!n) return false;
        b->count[y] = n;
    }
    return true;
}

static bool propagate(Board *b, int x, int p)
{
    if (!place(b, x, p)) return false;
    bool changed;
    do {
        changed = false;
        for (int y = 0; y < CELLS; ++y) {
            if (b->piece[y] >= 0 || b->count[y] != 1) continue;
            int w = 0;
            while (w < 15 && !b->domain[y][w])
                ++w;
            if (w == 15) abort();
            if (!place(b, y, 64 * w + first(b->domain[y][w]))) return false;
            changed = true;
        }
    } while (changed);
    return true;
}

/* Order only. Start with a smallest domain, breaking ties in favour
 * of more placed neighbours. A two-seat score can refine that choice. */
static int choose(const Board *b)
{
    int best = -1, small = 961, most = -1;
    for (int x = 0; x < CELLS; ++x) {
        if (b->piece[x] >= 0 || b->count[x] > small) continue;
        int n = 0;
        for (int i = 0; i < 3; ++i)
            n += b->piece[rules->neighbor[x][i]] >= 0;
        if (b->count[x] < small || n > most) {
            best = x;
            small = b->count[x];
            most = n;
        }
    }
    return pick_pair(b->piece, b->domain, b->count, best);
}

static uint64_t mix(uint64_t h, uint64_t value) { return (h ^ value) * UINT64_C(1099511628211); }

static uint64_t state_key(const Board *b)
{
    uint64_t h = 1;
    for (int x = 0; x < CELLS; ++x) {
        h = mix(h, b->piece[x] + 1);
        h = mix(h, b->count[x]);
        for (int w = 0; w < 15; ++w)
            h = mix(h, b->domain[x][w]);
    }
    return mix(h, 1);
}

/* The optional short trace uses the archived 16-bit preorder format. */
static void emit(unsigned value)
{
    if (value > 65535 || putc(value & 255, trace) == EOF || putc(value >> 8, trace) == EOF)
        fail("trace write");
}

static void visit(unsigned depth, uint64_t path);

static void attempt(unsigned depth, int x, int p, uint64_t path)
{
    unsigned token = depth ? p : 6 * x + ((p % 6) & ~1);
    if (depth < prefix_length && token != prefix[depth]) return;
    seats[depth] = x;
    moves[depth] = p;
    path = mix(path, ((uint64_t)depth << 24) | (x << 12) | p);
    if (depth >= prefix_length) {
        ++trials;
        fingerprint += path;
    } else if (trace) {
        emit(x);
        emit(p);
    }
    Board *parent = stack + depth, *child = parent + 1;
    *child = *parent;
    if (!propagate(child, x, p)) {
        if (trace && depth >= prefix_length) emit(p);
        return;
    }
    if (!filter(child->piece, parent->piece, depth + 1, child->domain, child->count, rules)) {
        if (trace && depth >= prefix_length) emit(p + 1024 * rejection);
        return;
    }
    /* Once this slice fills, unwind through every remaining sibling.
     * Each live subtree becomes exactly one new unit of work. */
    if (depth >= prefix_length && visits >= budget) {
        if (trace) emit(p + 7 * 1024);
        printf("P %" PRIu64, state_key(child));
        for (unsigned j = 0; j <= depth; ++j)
            printf(" %d", j ? moves[j] : 6 * seats[j] + ((moves[j] % 6) & ~1));
        putchar('\n');
        ++deferred;
        return;
    }
    if (trace && depth >= prefix_length) emit(p + 1024);
    visit(depth + 1, path);
}

static void visit(unsigned depth, uint64_t path)
{
    Board *b = stack + depth;
    if (depth == prefix_length) {
        uint64_t key = state_key(b);
        if (++reached != 1 || (expected && key != expected)) fail("prefix mismatch");
        printf("R %" PRIu64 "\n", key);
    }
    if (depth >= prefix_length) ++visits;
    if (!depth) {
        /* 16 seats, 3 turns, piece 23. All ten faces are equivalent. */
        for (int r = 0; r < 6; ++r)
            for (int x = 0; x < 16; ++x)
                if (r % 2 == parity[x]) attempt(0, x, 6 * 22 + r, path);
        return;
    }
    if (b->placed == CELLS) {
        if (depth < prefix_length) fail("prefix beyond a full board");
        if (trace) {
            emit(255); /* historical record of a rejected two-loop board */
            for (int x = 0; x < CELLS; ++x)
                emit(b->piece[x]);
        }
        ++complete;
        printf("B %u %d", depth, stack[depth - 1].placed);
        for (unsigned j = 0; j < depth; ++j)
            printf(" %d %d", seats[j], moves[j]);
        for (int x = 0; x < CELLS; ++x)
            printf(" %d", b->piece[x]);
        putchar('\n');
        return;
    }
    int x = choose(b);
    if (x < 0 || b->count[x] <= 0 || depth >= CELLS) fail("invalid search state");
    if (trace && depth >= prefix_length) {
        unsigned n = b->count[x];
        emit(x + 256 * (n < 255 ? n : 255));
        if (n >= 255) emit(n);
    }
    for (int w = 0; w < 15; ++w)
        for (uint64_t bits = b->domain[x][w]; bits; bits &= bits - 1)
            attempt(depth, x, w * 64 + first(bits), path);
}

static uint64_t number(const char *s)
{
    char *end;
    errno = 0;
    unsigned long long v = strtoull(s, &end, 10);
    if (errno || end == s || *end || *s < '0' || *s > '9') fail("number expected");
    return v;
}

/* Private worker protocol. The Python driver pins the input data, checks
 * each reported board and accounts for all the exported subtrees. */
int main(int argc, char **argv)
{
    if (argc < 6) fail("expected mode, catalogue, tables, quota, fingerprint and optional prefix");
    archived_order = !strcmp(argv[1], "archive");
    discovery_order = !strcmp(argv[1], "discovery");
    bool historical = archived_order || discovery_order || !strcmp(argv[1], "original");
    bool edges = !strcmp(argv[1], "edges");
    if (!historical && !edges && strcmp(argv[1], "gold")) fail("mode");
    prepare(argv[2], argv[3], historical, edges);
    budget = number(argv[4]);
    expected = number(argv[5]);
    if (argc > 6 && !strcmp(argv[6], "--trace")) {
        if (!historical || argc < 9 || !(trace = fopen(argv[7], "wbx"))) fail("example trace");
        argc -= 2;
        argv += 2;
    }
    if (!budget || argc > 6 + CELLS) fail("invalid work unit");
    prefix_length = argc - 6;
    if (trace) emit(prefix_length);
    for (unsigned i = 0; i < prefix_length; ++i) {
        uint64_t v = number(argv[6 + i]);
        if (v >= 960 || (!i && (v >= 96 || v % 2))) fail("invalid prefix");
        prefix[i] = v;
    }
    visit(0, 1);
    if (trace && fclose(trace)) fail("trace close");
    if (reached != 1) fail("prefix did not reach a live node");
    printf("W %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", visits, trials, complete,
           fingerprint, deferred);
    if (fflush(stdout) || ferror(stdout)) fail("incomplete output");
    return 0;
}
