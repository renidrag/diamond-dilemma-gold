/* Necessary conditions from the three corners of a triangle. The inputs
 * are just occupancy masks and vertex degrees. There is no line pairing
 * here, so correcting the connections on a piece cannot affect the result.
 *
 * Number physical sides 3*(label-1) + A/B/C. Starting from the incoming
 * side of a piece in a ring, leave by the following side in cyclic order.
 * At a vertex of degree n, a centre with two neighbours leaves n-3 missing
 * pieces. Enumerate each such run. No piece can be used twice.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { PIECES = 160, SIDES = 480, MAX_OPTIONS = 64, POSES = 48 };
typedef struct {
    uint16_t side[3];
} Run;
typedef struct {
    unsigned size, capacity;
    Run *runs;
} Options;
typedef struct {
    int missing[3];
    uint64_t mask;
} Shape;

static int degree[SIDES], partners[SIDES][MAX_OPTIONS], start[SIDES];
static bool match[SIDES][SIDES];
static Shape shapes[POSES];
static int shape_count, pairs;
static Options *lists;
static bool occupied[PIECES];

static void need(bool ok)
{
    if (!ok) {
        fputs("corner table generation failed\n", stderr);
        exit(1);
    }
}

static void put_le(uint64_t v, int n)
{
    for (int i = 0; i < n; i++) {
        need(putchar(v & 255) != EOF);
        v >>= 8;
    }
    need(!v);
}

static int following(int a) { return a - a % 3 + (a + 1) % 3; }

static void read_input(void)
{
    unsigned bits[SIDES], reversed[SIDES] = {0};
    for (int a = 0; a < SIDES; ++a) {
        need(scanf("%u", &bits[a]) == 1 && bits[a] < 2048);
        for (int k = 0; k < 11; k++)
            reversed[a] |= ((bits[a] >> k) & 1) << (10 - k);
    }
    for (int a = 0; a < SIDES; ++a) {
        for (int b = 0; b < SIDES; ++b)
            if (a / 3 != b / 3 && bits[a] == reversed[b]) {
                need(degree[a] < MAX_OPTIONS);
                match[a][b] = true;
                partners[a][degree[a]++] = b;
            }
        need(degree[a] > 0);
    }
    for (int a = 0; a < SIDES; ++a) {
        start[a] = pairs;
        pairs += degree[a] * degree[following(a)];
    }
    need(pairs == 70038);
    lists = calloc(3 * pairs, sizeof(*lists));
    need(lists != NULL);

    /* The same triple of degrees often occurs at many different poses. */
    for (int i = 0; i < POSES; ++i) {
        int m[3];
        for (int j = 0; j < 3; ++j) {
            int valence;
            need(scanf("%d", &valence) == 1 && valence >= 4 && valence <= 6);
            m[j] = valence - 3;
        }
        int h = 0;
        while (h < shape_count && memcmp(m, shapes[h].missing, sizeof m))
            ++h;
        if (h == shape_count) memcpy(shapes[shape_count++].missing, m, sizeof m);
        shapes[h].mask |= UINT64_C(1) << i;
    }
}

static void append(Options *row, Run run)
{
    if (row->size == row->capacity) {
        row->capacity = row->capacity ? 2 * row->capacity : 4;
        row->runs = realloc(row->runs, sizeof(Run) * row->capacity);
        need(row->runs != NULL);
    }
    row->runs[row->size++] = run;
}

/* left is the physical side facing the centre. Its preceding side is
 * the one on which it must meet the last piece of the missing run. */
static void enumerate(int last, int target, int key, int depth, Run run)
{
    int outgoing = following(last);
    for (int i = 0; i < degree[outgoing]; ++i) {
        int p = partners[outgoing][i];
        if (occupied[p / 3]) continue;
        run.side[depth] = p;
        if (match[following(p)][target]) append(&lists[depth * pairs + key], run);
        if (depth < 2) {
            occupied[p / 3] = true;
            enumerate(p, target, key, depth + 1, run);
            occupied[p / 3] = false;
        }
    }
}

static void build_runs(void)
{
    for (int a = 0; a < SIDES; ++a) {
        int b = following(a);
        for (int i = 0; i < degree[a]; ++i)
            for (int j = 0; j < degree[b]; ++j) {
                int left = partners[a][i], right = partners[b][j];
                if (left / 3 == right / 3) continue;
                occupied[a / 3] = occupied[left / 3] = occupied[right / 3] = true;
                enumerate(right, following(following(left)), start[a] + i * degree[b] + j, 0,
                          (Run){{0}});
                occupied[a / 3] = occupied[left / 3] = occupied[right / 3] = false;
            }
    }
}

typedef struct {
    const Options *choices;
    int length;
} Corner;

/* The three missing runs occupy disjoint seats on this particular mesh.
 * Even allowing arbitrary connections on all outer edges, they must be
 * able to draw on disjoint sets of leftover pieces. */
static bool fits(const Corner corner[3], int level)
{
    if (level == 3) return true;
    const Options *row = corner[level].choices;
    int n = corner[level].length;
    for (unsigned i = 0; i < row->size; ++i) {
        const uint16_t *run = row->runs[i].side;
        int j = 0;
        while (j < n && !occupied[run[j] / 3])
            ++j;
        if (j < n) continue;
        for (j = 0; j < n; ++j)
            occupied[run[j] / 3] = true;
        bool ok = fits(corner, level + 1);
        for (j = 0; j < n; ++j)
            occupied[run[j] / 3] = false;
        if (ok) return true;
    }
    return false;
}

static uint64_t placements(int a, int i, int j, int k)
{
    int x = partners[a][i] / 3, y = partners[a + 1][j] / 3, z = partners[a + 2][k] / 3;
    if (x == y || x == z || y == z) return 0;
    occupied[a / 3] = occupied[x] = occupied[y] = occupied[z] = true;
    int key[3] = {start[a] + i * degree[a + 1] + j, start[a + 1] + j * degree[a + 2] + k,
                  start[a + 2] + k * degree[a] + i};
    uint64_t mask = 0;
    for (int h = 0; h < shape_count; ++h) {
        Corner corner[3];
        for (int s = 0; s < 3; ++s) {
            int n = shapes[h].missing[s];
            corner[s] = (Corner){&lists[(n - 1) * pairs + key[s]], n};
            if (corner[s].choices->size < corner[0].choices->size) {
                Corner tmp = corner[0];
                corner[0] = corner[s];
                corner[s] = tmp;
            }
        }
        if (fits(corner, 0)) mask |= shapes[h].mask;
    }
    occupied[a / 3] = occupied[x] = occupied[y] = occupied[z] = false;
    return mask;
}

int main(void)
{
    read_input();
    build_runs();
    for (int a = 0; a < SIDES; ++a)
        put_le(degree[a], 1);
    for (int a = 0; a < SIDES; ++a)
        for (int i = 0; i < degree[a]; ++i)
            put_le(partners[a][i], 2);
    for (int a = 0; a < SIDES; a += 3)
        for (int i = 0; i < degree[a]; ++i)
            for (int j = 0; j < degree[a + 1]; ++j)
                for (int k = 0; k < degree[a + 2]; ++k)
                    put_le(placements(a, i, j, k), 6);
    /* At search time the short lists are cheap enough to test again
     * against the current board. Code 33 skips that test entirely. */
    for (int j = 0; j < 3 * pairs; ++j) {
        const Options *o = &lists[j];
        put_le(o->size > 32 ? 33 : o->size, 1);
        if (o->size <= 32)
            for (unsigned i = 0; i < o->size; ++i)
                for (int k = 0; k <= j / pairs; ++k)
                    put_le(o->runs[i].side[k], 2);
        free(o->runs);
    }
    free(lists);
    need(!fflush(stdout) && !ferror(stdout));
    return 0;
}
