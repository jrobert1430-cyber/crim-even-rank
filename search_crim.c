#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Fast CRIM (Column-Row Impartial Merge) P/N-position searcher
 * inside an R x C bounding box using (R+C)-bit boundary words.
 *
 * Encoding of partition lambda with <= R rows and largest part <= C:
 *   An L = (R + C)-bit integer mask with popcount(mask) == R.
 *   Bit positions 0 .. L-1 (from LSB to MSB):
 *     '1' at bit p = a row whose length is (# of '0's strictly below bit p).
 *     '0' at bit q = a column whose height is (# of '1's strictly above bit q).
 *   Empty partition: all R '1's at bits 0..R-1, all C '0's at bits R..L-1.
 *     mask = (1u << R) - 1.
 *   Notice:
 *     - Every '1' at position p with at least one '0' below it represents a positive row.
 *       Removing that row deletes bit p and inserts a '1' at bit 0:
 *         new_mask = ((mask & ~(1u << p)) & ((1u << p) - 1)) << 1 | 1 | (mask & ~((1u << (p+1)) - 1))
 *       Wait: bits 0..p-1 shift left by 1 (to 1..p), bit 0 becomes 1, bits p+1..L-1 stay unchanged!
 *       Let low = mask & ((1u << p) - 1); high = mask & ~((1u << (p+1)) - 1);
 *       new_mask = high | (low << 1) | 1u;
 *       Notice new_mask < mask ALWAYS because bit p was 1 and low < (1u << p),
 *       wait: if low has bit p-1 == 1, then (low << 1) sets bit p to 1, and shifts a 0 up!
 *       Let's check: does new_mask < mask ALWAYS hold?
 *         Suppose mask = ...10... (at p, p-1). low has bit p-1 = 0. So (low << 1) has bit p = 0!
 *         Suppose mask = ...110... (at p, p-1, p-2). Moving bit p to 0 shifts bits 0..p-1 left by 1:
 *         value change: -2^p + low + 1. Since low <= 2^p - 1 and at least one 0 is in bits 0..p-1,
 *         low <= 2^p - 2, so low + 1 <= 2^p - 1 < 2^p => new_mask < mask STRICTLY!
 *     - Every '0' at position q with at least one '1' above it represents a nonempty column.
 *       Removing that column deletes bit q and inserts a '0' at bit L-1:
 *         bits 0..q-1 stay unchanged; bits q+1..L-1 shift RIGHT by 1 (to q..L-2); bit L-1 becomes 0!
 *         low = mask & ((1u << q) - 1);
 *         high = mask >> (q + 1);
 *         new_mask = low | (high << q);
 *       Since high > 0 (there is a '1' above q), high << q < high << (q+1), so new_mask < mask STRICTLY!
 *
 * THEREFORE: Iterating over all masks with popcount == R in INCREASING integer order
 * (Gosper's hack!) is a STRICT TOPOLOGICAL ORDER of the CRIM game DAG!!
 *
 * Furthermore, combinatorial number system (binom rank) gives a perfect bijection
 *   rank(mask) in [0, C(R+C, R) - 1]
 * using O(R+C) bit ops, and we store 1 bit per state (isP = 1 iff P-position)!
 */

static uint64_t binom[64][64];

static void init_binom(void) {
    for (int n = 0; n < 64; n++) {
        binom[n][0] = 1;
        for (int k = 1; k <= n; k++)
            binom[n][k] = binom[n-1][k-1] + binom[n-1][k];
    }
}

static inline uint64_t mask_to_idx(uint32_t m) {
    uint64_t idx = 0;
    int k = 1;
    while (m) {
        int p = __builtin_ctz(m);
        idx += binom[p][k];
        k++;
        m &= m - 1;
    }
    return idx;
}

static void print_partition(uint32_t m, int L) {
    int parts[64], nparts = 0;
    int zeros = 0;
    for (int i = 0; i < L; i++) {
        if ((m >> i) & 1u) {
            if (zeros > 0) parts[nparts++] = zeros;
        } else {
            zeros++;
        }
    }
    printf("(");
    int sum = 0;
    for (int i = nparts - 1; i >= 0; i--) {
        printf("%d%s", parts[i], i > 0 ? "," : "");
        sum += parts[i];
    }
    int maxp = nparts > 0 ? parts[nparts - 1] : 0;
    int rk = maxp - nparts;
    printf(") [n=%d, r=%d, c=%d, rank=%d]\n", sum, nparts, maxp, rk);
}

static void run_box(int R, int C, int max_print_ce) {
    int L = R + C;
    uint64_t total = binom[L][R];
    uint8_t *isP = (uint8_t *)calloc((total + 7) / 8, 1);
    if (!isP) { fprintf(stderr, "OOM for %dx%d\n", R, C); exit(1); }

    uint32_t m = (1u << R) - 1u;
    uint32_t limit = 1u << L;
    uint64_t p_count = 0, odd_ce = 0;
    uint64_t p_by_n[256] = {0};

    for (uint64_t idx = 0; idx < total; idx++) {
        /* Compute number of nonzero rows, largest part, size */
        /* Fast check: does m have any move to a P-position? */
        int winning = 0;

        /* 1. Row removals: any '1' bit above the lowest '0' bit */
        uint32_t inv = (~m) & (limit - 1u);
        int first0 = __builtin_ctz(inv); /* lowest 0-bit; every 1-bit above first0 is a positive row */
        uint32_t pos_ones = m & (~((1u << (first0 + 1)) - 1u));
        uint32_t tmp = pos_ones;
        while (tmp) {
            int p = __builtin_ctz(tmp);
            /* Avoid duplicate moves for equal-length rows: only test highest/lowest 1 in a run */
            uint32_t low = m & ((1u << p) - 1u);
            uint32_t high = m & ~((1u << (p + 1)) - 1u);
            uint32_t nm = high | (low << 1) | 1u;
            uint64_t nidx = mask_to_idx(nm);
            if ((isP[nidx >> 3] >> (nidx & 7)) & 1u) {
                winning = 1;
                break;
            }
            tmp &= tmp - 1u;
        }

        /* 2. Column removals: any '0' bit below the highest '1' bit */
        if (!winning) {
            int last1 = 31 - __builtin_clz(m);
            uint32_t pos_zeros = inv & ((1u << last1) - 1u);
            tmp = pos_zeros;
            while (tmp) {
                int q = __builtin_ctz(tmp);
                uint32_t low = m & ((1u << q) - 1u);
                uint32_t high = m >> (q + 1);
                uint32_t nm = low | (high << q);
                uint64_t nidx = mask_to_idx(nm);
                if ((isP[nidx >> 3] >> (nidx & 7)) & 1u) {
                    winning = 1;
                    break;
                }
                tmp &= tmp - 1u;
            }
        }

        if (!winning) {
            isP[idx >> 3] |= (uint8_t)(1u << (idx & 7));
            p_count++;
            /* Compute r = popcount(pos_ones), c = popcount(pos_zeros) */
            int r = __builtin_popcount(pos_ones);
            int last1 = 31 - __builtin_clz(m);
            int c = __builtin_popcount(inv & ((1u << last1) - 1u));
            int rank_parity = (r ^ c) & 1;
            if (rank_parity) {
                odd_ce++;
                if ((int)odd_ce <= max_print_ce) {
                    printf("!!! COUNTEREXAMPLE #%llu: ", (unsigned long long)odd_ce);
                    print_partition(m, L);
                }
            }
            if (R <= 10 && C <= 10) {
                /* count cells */
                int zeros = 0, cells = 0;
                for (int i = 0; i < L; i++) {
                    if ((m >> i) & 1u) cells += zeros;
                    else zeros++;
                }
                if (cells < 256) p_by_n[cells]++;
            }
        }

        /* Gosper's hack for next mask with R bits set */
        uint32_t u = m & -m;
        uint32_t v = m + u;
        if (v == 0) break;
        m = v + (((v ^ m) / u) >> 2);
    }

    printf("Box %2dx%2d: total=%10llu, P-positions=%8llu, ODD-RANK COUNTEREXAMPLES=%llu\n",
           R, C, (unsigned long long)total, (unsigned long long)p_count, (unsigned long long)odd_ce);
    if (R == 10 && C == 10) {
        printf("P-counts by n (0..10): ");
        for (int n = 0; n <= 10; n++) printf("%d:%llu ", n, (unsigned long long)p_by_n[n]);
        printf("\n");
    }
    free(isP);
}

int main(void) {
    init_binom();
    run_box(10, 10, 20);
    run_box(12, 12, 20);
    run_box(4, 26, 20);
    run_box(5, 22, 20);
    run_box(6, 20, 20);
    run_box(7, 18, 20);
    run_box(8, 16, 20);
    run_box(13, 13, 20);
    return 0;
}
