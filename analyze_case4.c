#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t binom[64][64];
static void init_binom(void) {
    for (int n = 0; n < 64; n++) {
        binom[n][0] = 1;
        for (int k = 1; k <= n; k++)
            binom[n][k] = binom[n-1][k-1] + binom[n-1][k];
    }
}
static inline uint64_t mask_to_idx(uint32_t m) {
    uint64_t idx = 0; int k = 1;
    while (m) { int p = __builtin_ctz(m); idx += binom[p][k]; k++; m &= m - 1; }
    return idx;
}

static void decode_parts(uint32_t m, int L, int *parts, int *nparts) {
    int tmp[64], cnt = 0, zeros = 0;
    for (int i = 0; i < L; i++) {
        if ((m >> i) & 1u) { if (zeros > 0) tmp[cnt++] = zeros; }
        else zeros++;
    }
    *nparts = cnt;
    for (int i = 0; i < cnt; i++) parts[i] = tmp[cnt - 1 - i];
}

static void print_parts(const int *parts, int nparts) {
    printf("(");
    for (int i = 0; i < nparts; i++) printf("%d%s", parts[i], i + 1 < nparts ? "," : "");
    printf(")");
}

static uint32_t remove_row_idx(uint32_t m, int L, int row_from_top) {
    /* row_from_top = 0 is largest part (highest 1-bit) */
    int seen = 0;
    for (int p = L - 1; p >= 0; p--) {
        if ((m >> p) & 1u) {
            if (seen == row_from_top) {
                uint32_t low = m & ((1u << p) - 1u);
                uint32_t high = m & ~((1u << (p + 1)) - 1u);
                return high | (low << 1) | 1u;
            }
            seen++;
        }
    }
    return m;
}

static uint32_t remove_col_idx(uint32_t m, int L, int col_from_left) {
    /* col_from_left = 0 is column 1 (lowest 0-bit) */
    int seen = 0;
    for (int q = 0; q < L; q++) {
        if (!((m >> q) & 1u)) {
            if (seen == col_from_left) {
                uint32_t low = m & ((1u << q) - 1u);
                uint32_t high = m >> (q + 1);
                return low | (high << q);
            }
            seen++;
        }
    }
    return m;
}

int main(void) {
    init_binom();
    int R = 11, C = 11, L = R + C;
    uint64_t total = binom[L][R];
    uint8_t *isP = (uint8_t *)calloc((total + 7) / 8, 1);

    uint32_t m = (1u << R) - 1u;
    uint32_t limit = 1u << L;

    uint64_t case4_total = 0;
    uint64_t both_end_fail = 0;
    uint64_t min_win_moves = 999999;

    for (uint64_t idx = 0; idx < total; idx++) {
        int winning = 0;
        uint32_t inv = (~m) & (limit - 1u);
        int first0 = __builtin_ctz(inv);
        uint32_t pos_ones = m & (~((1u << (first0 + 1)) - 1u));
        uint32_t tmp = pos_ones;
        while (tmp) {
            int p = __builtin_ctz(tmp);
            uint32_t nm = (m & ~((1u << (p + 1)) - 1u)) | ((m & ((1u << p) - 1u)) << 1) | 1u;
            uint64_t nidx = mask_to_idx(nm);
            if ((isP[nidx >> 3] >> (nidx & 7)) & 1u) { winning = 1; break; }
            tmp &= tmp - 1u;
        }
        int last1 = 31 - __builtin_clz(m);
        uint32_t pos_zeros = inv & ((1u << last1) - 1u);
        if (!winning) {
            tmp = pos_zeros;
            while (tmp) {
                int q = __builtin_ctz(tmp);
                uint32_t nm = (m & ((1u << q) - 1u)) | ((m >> (q + 1)) << q);
                uint64_t nidx = mask_to_idx(nm);
                if ((isP[nidx >> 3] >> (nidx & 7)) & 1u) { winning = 1; break; }
                tmp &= tmp - 1u;
            }
        }
        if (!winning) {
            isP[idx >> 3] |= (uint8_t)(1u << (idx & 7));
        } else {
            /* Analyze odd-rank Case 4 positions! */
            int r = __builtin_popcount(pos_ones);
            int c = __builtin_popcount(pos_zeros);
            if (((r ^ c) & 1) && r >= 3 && c >= 3) {
                int parts[64], nparts;
                decode_parts(m, L, parts, &nparts);
                int dR = parts[0] - parts[1];
                int dC = 0;
                for (int i = 0; i < nparts; i++) if (parts[i] == 1) dC++;
                if ((dR & 1) && (dC & 1)) {
                    case4_total++;
                    /* Check col c-1 (last col) and row r-1 (last row) */
                    uint32_t nm_c = remove_col_idx(m, L, c - 1);
                    uint32_t nm_r = remove_row_idx(m, L, r - 1);
                    uint64_t ic = mask_to_idx(nm_c), ir = mask_to_idx(nm_r);
                    int win_c = (isP[ic >> 3] >> (ic & 7)) & 1u;
                    int win_r = (isP[ir >> 3] >> (ir & 7)) & 1u;
                    if (!win_c && !win_r) {
                        both_end_fail++;
                        /* Count ALL winning moves and print first 25 */
                        int wcnt = 0;
                        if (both_end_fail <= 25) {
                            printf("HARD #%llu: ", (unsigned long long)both_end_fail);
                            print_parts(parts, nparts);
                            printf(" wins via:");
                        }
                        for (int ri = 0; ri < r; ri++) {
                            if (ri > 0 && parts[ri] == parts[ri-1]) continue;
                            uint32_t nm = remove_row_idx(m, L, ri);
                            uint64_t ni = mask_to_idx(nm);
                            if ((isP[ni >> 3] >> (ni & 7)) & 1u) {
                                wcnt++;
                                if (both_end_fail <= 25) printf(" R%d(len=%d)", ri+1, parts[ri]);
                            }
                        }
                        for (int ci = 0; ci < c; ci++) {
                            /* height of col ci+1 */
                            int h = 0;
                            for (int i = 0; i < r; i++) if (parts[i] >= ci + 1) h++;
                            if (ci > 0) {
                                int hp = 0;
                                for (int i = 0; i < r; i++) if (parts[i] >= ci) hp++;
                                if (h == hp) continue;
                            }
                            uint32_t nm = remove_col_idx(m, L, ci);
                            uint64_t ni = mask_to_idx(nm);
                            if ((isP[ni >> 3] >> (ni & 7)) & 1u) {
                                wcnt++;
                                if (both_end_fail <= 25) printf(" C%d(ht=%d)", ci+1, h);
                            }
                        }
                        if (both_end_fail <= 25) printf(" [total=%d]\n", wcnt);
                        if ((uint64_t)wcnt < min_win_moves) min_win_moves = wcnt;
                    }
                }
            }
        }

        uint32_t u = m & -m;
        uint32_t v = m + u;
        if (v == 0) break;
        m = v + (((v ^ m) / u) >> 2);
    }

    printf("11x11 Case4 (dR odd, dC odd, r>=3, c>=3): total=%llu, both_end_fail=%llu, min_win_moves=%llu\n",
           (unsigned long long)case4_total, (unsigned long long)both_end_fail, (unsigned long long)min_win_moves);
    free(isP);
    return 0;
}
