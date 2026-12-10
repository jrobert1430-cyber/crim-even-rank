#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Fast O(r * c) P* oracle for even-rank partitions!
 * Given a partition lam[0..r-1] (strictly positive, non-increasing, r >= 0):
 *   First check if rank = lam[0] - r is even (empty has rank 0 = even -> P*).
 *   For each (i, j) with 0 <= i <= r, 0 <= j <= c (where c = lam[0]):
 *     sub-partition lam(i, j) has rows max(0, lam[k] - j) for k >= i.
 *     It is empty iff i == r or lam[i] <= j.
 *     If nonempty:
 *       r_ij = number of k >= i with lam[k] > j  (= col_ht[j] - i)
 *       c_ij = lam[i] - j
 *       rank_ij = c_ij - r_ij.
 *       Only states with even rank_ij matter!
 *       Down move (i+1, j): allowed iff dR = (lam[i] - j) - max(0, lam[i+1] - j) is ODD
 *         (equivalently rank(i+1, j) is even, note empty has rank 0 = even!).
 *       Right move (i, j+1): allowed iff dC = (col_ht[j] - i) - max(0, col_ht[j+1] - i) is ODD
 *         (equivalently rank(i, j+1) is even!).
 *     DP backwards from (r, c) to (0, 0):
 *       if empty -> P* = 1
 *       else P*[i][j] = 1 iff NEITHER allowed down-move nor allowed right-move lands on P* == 1!
 */

#define MAXN 64

static int is_P_star(const int *lam, int r) {
    if (r == 0) return 1;
    int c = lam[0];
    if (((c ^ r) & 1) != 0) return 0; /* odd rank cannot be P* */

    int col_ht[MAXN + 1];
    for (int j = 0; j < c; j++) {
        int h = 0;
        while (h < r && lam[h] > j) h++;
        col_ht[j] = h;
    }
    col_ht[c] = 0;

    static uint8_t dp[MAXN + 1][MAXN + 1];
    for (int i = r; i >= 0; i--) {
        for (int j = c; j >= 0; j--) {
            if (i == r || j == c || lam[i] <= j) {
                dp[i][j] = 1; /* empty partition is P */
                continue;
            }
            int r_ij = col_ht[j] - i;
            int c_ij = lam[i] - j;
            if (((c_ij ^ r_ij) & 1) != 0) {
                dp[i][j] = 0; /* odd rank -> not in P* */
                continue;
            }
            /* Check down move (i+1, j) */
            int next_c = (i + 1 < r && lam[i + 1] > j) ? (lam[i + 1] - j) : 0;
            int dR = c_ij - next_c;
            int win = 0;
            if ((dR & 1) && dp[i + 1][j]) win = 1;
            /* Check right move (i, j+1) */
            if (!win) {
                int next_r = (j + 1 < c && col_ht[j + 1] > i) ? (col_ht[j + 1] - i) : 0;
                int dC = r_ij - next_r;
                if ((dC & 1) && dp[i][j + 1]) win = 1;
            }
            dp[i][j] = (uint8_t)(win ? 0 : 1);
        }
    }
    return dp[0][0];
}

/* Count distinct P* moves from an odd-rank partition lam[0..r-1] */
static int count_pstar_moves(const int *lam, int r) {
    int tmp[MAXN];
    int wins = 0;
    int c = lam[0];
    /* Row removals */
    for (int i = 0; i < r; i++) {
        if (i > 0 && lam[i] == lam[i - 1]) continue;
        int nr = 0;
        for (int k = 0; k < r; k++) if (k != i) tmp[nr++] = lam[k];
        if (is_P_star(tmp, nr)) wins++;
    }
    /* Column removals */
    int prev_h = -1;
    for (int j = 1; j <= c; j++) {
        int h = 0;
        while (h < r && lam[h] >= j) h++;
        if (h == prev_h) continue;
        prev_h = h;
        int nr = 0;
        for (int k = 0; k < r; k++) {
            int v = (lam[k] >= j) ? (lam[k] - 1) : lam[k];
            if (v > 0) tmp[nr++] = v;
        }
        if (is_P_star(tmp, nr)) wins++;
    }
    return wins;
}

/* Verify is_P_star matches exact DP on 10x10 box */
static uint64_t binom[64][64];
static void init_binom(void) {
    for (int n = 0; n < 64; n++) {
        binom[n][0] = 1;
        for (int k = 1; k <= n; k++) binom[n][k] = binom[n-1][k-1] + binom[n-1][k];
    }
}
static inline uint64_t mask_to_idx(uint32_t m) {
    uint64_t idx = 0; int k = 1;
    while (m) { int p = __builtin_ctz(m); idx += binom[p][k]; k++; m &= m - 1; }
    return idx;
}

static void verify_oracle_10x10(void) {
    int R = 10, C = 10, L = R + C;
    uint64_t total = binom[L][R];
    uint8_t *isP = (uint8_t *)calloc((total + 7) / 8, 1);
    uint32_t m = (1u << R) - 1u, limit = 1u << L;
    int mismatches = 0;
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
        if (!winning) isP[idx >> 3] |= (uint8_t)(1u << (idx & 7));

        /* Decode and compare with is_P_star */
        int parts[32], tparts[32], cnt = 0, zeros = 0;
        for (int i = 0; i < L; i++) {
            if ((m >> i) & 1u) { if (zeros > 0) tparts[cnt++] = zeros; }
            else zeros++;
        }
        for (int i = 0; i < cnt; i++) parts[i] = tparts[cnt - 1 - i];
        int pstar = is_P_star(parts, cnt);
        if (pstar != (!winning)) mismatches++;

        uint32_t u = m & -m, v = m + u;
        if (v == 0) break;
        m = v + (((v ^ m) / u) >> 2);
    }
    printf("Oracle verification on 10x10 (%llu partitions): mismatches=%d\n",
           (unsigned long long)total, mismatches);
    free(isP);
}

/* Simple xorshift64 RNG */
static uint64_t rng_state = 0x123456789abcdef1ULL;
static inline uint64_t xrand(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return rng_state = x;
}

static void print_lam(const int *lam, int r) {
    printf("(");
    int s = 0;
    for (int i = 0; i < r; i++) { printf("%d%s", lam[i], i + 1 < r ? "," : ""); s += lam[i]; }
    printf(") [n=%d, r=%d, c=%d]\n", s, r, r > 0 ? lam[0] : 0);
}

int main(void) {
    init_binom();
    verify_oracle_10x10();

    /* Random + hill-climbing search for odd-rank counterexample up to 40x40! */
    int found_ce = 0;
    int min_wins = 999;
    int total_evals = 0;

    for (int trial = 0; trial < 20000; trial++) {
        int r = 4 + (int)(xrand() % 30);
        int c = 4 + (int)(xrand() % 30);
        if (((r ^ c) & 1) == 0) c++;
        if (c > 45) c -= 2;

        /* Generate random Case-4 odd-rank partition (dR odd, dC odd) */
        int lam[MAXN];
        lam[0] = c;
        int dC = 1 + 2 * (int)(xrand() % (r / 2));
        if (dC >= r) dC = 1;
        int s = r - dC; /* rows with length >= 2 */
        for (int i = s; i < r; i++) lam[i] = 1;
        if (s >= 2) {
            int max_b = c - 1;
            if (max_b < 2) max_b = 2;
            int b = 2 + (int)(xrand() % (max_b - 1));
            if (((c - b) & 1) == 0) {
                if (b > 2) b--;
                else if (b + 1 < c) b++;
            }
            lam[1] = b;
            for (int i = 2; i < s; i++) {
                lam[i] = 2 + (int)(xrand() % (lam[i - 1] - 1));
            }
        } else {
            /* hook, skip */
            continue;
        }
        /* Ensure sorted and odd rank */
        if (((lam[0] ^ r) & 1) == 0) continue;

        int cur_w = count_pstar_moves(lam, r);
        total_evals++;
        if (cur_w == 0) {
            printf("!!! FOUND COUNTEREXAMPLE ON INIT !!! ");
            print_lam(lam, r);
            found_ce++;
            if (found_ce >= 10) break;
        }
        if (cur_w < min_wins) min_wins = cur_w;

        /* Hill climb / SA for 80 steps trying to drive cur_w -> 0 */
        for (int step = 0; step < 80; step++) {
            int cand[MAXN];
            int nr = r;
            memcpy(cand, lam, sizeof(int) * r);
            int op = (int)(xrand() % 5);
            if (op == 0) {
                /* tweak a random row */
                int i = (int)(xrand() % nr);
                int lo = (i + 1 < nr) ? cand[i + 1] : 1;
                int hi = (i > 0) ? cand[i - 1] : 45;
                if (hi > lo) cand[i] = lo + (int)(xrand() % (hi - lo + 1));
            } else if (op == 1 && nr < 45) {
                /* insert a row */
                int pos = (int)(xrand() % (nr + 1));
                int lo = (pos < nr) ? cand[pos] : 1;
                int hi = (pos > 0) ? cand[pos - 1] : 45;
                int val = lo + (int)(xrand() % (hi - lo + 1));
                for (int k = nr; k > pos; k--) cand[k] = cand[k - 1];
                cand[pos] = val;
                nr++;
            } else if (op == 2 && nr > 3) {
                /* delete a row */
                int pos = (int)(xrand() % nr);
                for (int k = pos; k < nr - 1; k++) cand[k] = cand[k + 1];
                nr--;
            } else if (op == 3) {
                /* adjust row 0 by +-1 or +-2 */
                int delta = (xrand() & 1) ? 1 : -1;
                int nv = cand[0] + delta;
                if (nv >= cand[1] && nv <= 45) cand[0] = nv;
            } else {
                /* conjugate */
                int nc = cand[0];
                if (nc <= 45 && nr <= 45) {
                    int tmp[MAXN];
                    for (int j = 0; j < nc; j++) {
                        int h = 0; while (h < nr && cand[h] > j) h++;
                        tmp[j] = h;
                    }
                    nr = nc;
                    memcpy(cand, tmp, sizeof(int) * nr);
                }
            }
            if (nr < 3 || cand[0] < 3 || (((cand[0] ^ nr) & 1) == 0)) continue;
            int nw = count_pstar_moves(cand, nr);
            total_evals++;
            if (nw == 0) {
                printf("!!! FOUND COUNTEREXAMPLE ON STEP %d (trial %d) !!! ", step, trial);
                print_lam(cand, nr);
                found_ce++;
                break;
            }
            if (nw < min_wins) min_wins = nw;
            if (nw <= cur_w || (nw == cur_w + 1 && (xrand() % 8) == 0)) {
                memcpy(lam, cand, sizeof(int) * nr);
                r = nr;
                cur_w = nw;
            }
        }
        if (found_ce >= 10) break;
    }

    printf("SA search finished: total_evals=%d, min_wins=%d, found_ce=%d\n",
           total_evals, min_wins, found_ce);
    return 0;
}
