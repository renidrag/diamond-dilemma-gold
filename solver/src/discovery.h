/* The original discovery job used this simpler loop rule. */
/* A fixed digit on a fixed triangle is ONE segment, even if its two ends
 * face the same seam. Join these vertices across occupied seams once.
 * There are no names, direction choices or persistent paths in this test. */
static unsigned char segment[960][33], ends_at[960][18], end_count[960];

static void prepare_segments(const dd_catalogue *cat)
{
    for (int l = 0; l < 960; ++l) {
        int o = l % 6, count[10] = {0};
        for (int j = 0; j < 3; ++j) {
            int face = dd_tile_canonical_side(o, j);
            for (int k = 0; k < 11; ++k) {
                unsigned d = cat->entries[l / 6].canonical[11 * face + k] - '0';
                if (!d) continue;
                if (d > 9 || ++count[d] > 2) abort();
                int t = 11 * j + k;
                segment[l][t] = d;
                ends_at[l][end_count[l]++] = t;
            }
        }
        if (!end_count[l]) abort(); /* Commercial Gold requires every piece printed. */
        for (int d = 1; d <= 9; ++d)
            if (count[d] == 1) abort();
    }
}

static inline int line_root(unsigned short *parent, int u)
{
    while (parent[u])
        u = parent[u];
    return u;
}

/* Each open component has exactly two external ends. A return ending at
 * the same vacant triangle twice becomes an edge on that tile's digits.
 * A cycle in this little graph would seal a line before the last piece. */
static bool physical_cycles(const dd_gold_deductions *d, const int *a, poses *dom, int *counts)
{
    int fixed[160], n = 0;
    for (int x = 0; x < 160; ++x)
        if (a[x] >= 0) fixed[n++] = x;
    if (n == 160 || !n) return true;
    unsigned short parent[1600] = {0}, endpoint[1600] = {0};
    unsigned char needs[160] = {0}, match[160][16][2];
    int touched[160], size = 0;
    for (int i = 0; i < n; ++i) {
        int x = fixed[i], l = a[x];
        for (int h = 0; h < end_count[l]; ++h) {
            int port = ends_at[l][h], j = port / 11, y = d->neighbor[x][j];
            if (y > x || a[y] < 0) continue;
            int other = 11 * d->back[x][j] + 10 - port % 11;
            int digit = segment[a[y]][other];
            if (!digit) abort();
            int u = line_root(parent, 10 * x + segment[l][port]), v = line_root(parent, 10 * y + digit);
            if (u == v) return false;
            parent[u] = v;
        }
    }
    if (n == 159) return true;
    for (int i = 0; i < n; ++i) {
        int x = fixed[i], l = a[x];
        for (int h = 0; h < end_count[l]; ++h) {
            int port = ends_at[l][h], j = port / 11, y = d->neighbor[x][j];
            if (a[y] >= 0) continue;
            int other = 11 * d->back[x][j] + 10 - port % 11;
            int u = line_root(parent, 10 * x + segment[l][port]);
            int first = endpoint[u] - 1;
            if (first < 0) {
                endpoint[u] = 1 + 33 * y + other;
            } else if (first / 33 == y) {
                int index = needs[y]++;
                if (index >= 16) abort();
                if (!index) touched[size++] = y;
                match[y][index][0] = first % 33;
                match[y][index][1] = other;
            }
        }
    }
    for (int i = 0; i < size; ++i) {
        int x = touched[i];
        for (int w = 0; w < 15; ++w)
            for (uint64_t b = dom[x][w]; b; b &= b - 1) {
                int l = 64 * w + __builtin_ctzll(b);
                unsigned short local[10] = {0};
                for (int j = 0; j < needs[x]; ++j) {
                    int u = line_root(local, segment[l][match[x][j][0]]);
                    int v = line_root(local, segment[l][match[x][j][1]]);
                    if (!u || !v) abort();
                    if (u == v) {
                        dom[x][w] &= ~(b & -b);
                        if (!--counts[x]) return false;
                        break;
                    }
                    local[u] = v;
                }
            }
    }
    return true;
}
