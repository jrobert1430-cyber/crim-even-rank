#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

/* Test our EXACT closed-form formula for is_P_star(w) on ALL even-rank words in 10x10! */

static int is_P_star_dp(const int *w, int L) {
    /* w[0..L-1] in {0,1}, w[0]=0, w[L-1]=1, L even */
    if (L == 0) return 1;
    if (L & 1) return 0;
    /* Find all 0-positions q[0..c-1] and 1-positions p[0..r-1] (p in descending order) */
    int qpos[64], ppos[64], c = 0, r = 0;
    for (int i = 0; i < L; i++) {
        if (w[i] == 0) qpos[c++] = i;
        else ppos[r++] = i;
    }
    /* Reverse ppos so ppos[0] = L-1 (top row) */
    for (int i = 0; i < r / 2; i++) {
        int t = ppos[i]; ppos[i] = ppos[r-1-i]; ppos[r-1-i] = t;
    }
    uint8_t dp[65][65];
    for (int i = r; i >= 0; i--) {
        for (int j = c; j >= 0; j--) {
            if (i == r || j == c || qpos[j] > ppos[i]) {
                dp[i][j] = 1; /* empty */
                continue;
            }
            if (((ppos[i] - qpos[j]) & 1) == 0) {
                dp[i][j] = 0; /* odd rank */
                continue;
            }
            int win = 0;
            /* Down: i -> i+1 */
            if (i + 1 == r || ppos[i+1] < qpos[j]) {
                /* exits to empty -> P! */
                win = 1;
            } else if (((ppos[i+1] - qpos[j]) & 1) == 1 && dp[i+1][j]) {
                win = 1;
            }
            /* Right: j -> j+1 */
            if (!win) {
                if (j + 1 == c || qpos[j+1] > ppos[i]) {
                    win = 1;
                } else if (((ppos[i] - qpos[j+1]) & 1) == 1 && dp[i][j+1]) {
                    win = 1;
                }
            }
            dp[i][j] = (uint8_t)(win ? 0 : 1);
        }
    }
    return dp[0][0];
}

static int is_P_star_formula(const int *w, int L) {
    if (L == 0) return 1;
    if (L & 1) return 0;
    /* qstar = first 0 at an ODD index (or L if none) */
    /* pstar = last 1 at an EVEN index (or -1 if none) */
    int qstar = L, pstar = -1;
    for (int i = 0; i < L; i++) {
        if ((i & 1) == 1 && w[i] == 0) { qstar = i; break; }
    }
    for (int i = L - 1; i >= 0; i--) {
        if ((i & 1) == 0 && w[i] == 1) { pstar = i; break; }
    }
    int zpre = 0, osuf = 0;
    for (int i = 0; i < qstar; i++) if (w[i] == 0) zpre++;
    for (int i = pstar + 1; i < L; i++) if (w[i] == 1) osuf++;

    if (qstar < pstar) {
        return ((zpre ^ osuf) & 1) == 0;
    } else {
        /* Case II: pstar < qstar! What is the exact formula here? */
        /* Note: between pstar and qstar, every even index is 0 and every odd index is 1! */
        /* Let's check: how many 0s at even indices <= pstar, and how many 1s at odd indices >= qstar? */
        /* Wait: total 0s in [0, qstar) = zpre, total 1s in (pstar, L) = osuf. */
        /* Let k_mid = number of alternating (0,1) pairs strictly between pstar and qstar = (qstar - pstar - 1) / 2! */
        /* Wait: let's print if zpre != osuf mod 2 vs dp! */
        int z_left = 0, o_right = 0;
        for (int i = 0; i < pstar; i++) if (w[i] == 0) z_left++;
        for (int i = qstar + 1; i < L; i++) if (w[i] == 1) o_right++;
        /* In Case II, (k, l) exits to empty as soon as q_k > p_l!
         * Note: moving down/right ALWAYS flips (k + l) parity!
         * The exit boundary is q_k > p_l. Every state on the exit boundary is N?
         * Wait: if (k, l) has q_k < p_l, and the ONLY moves exit to empty -> N!
         * When is (0, 0) P in Case II?
         * Let's test if Case II is: (zpre - osuf) even? No, for staircase 0101 (L=4):
         * pstar = -1, qstar = 4, zpre = 2, osuf = 2 -> (2,1) is P!
         * For staircase 010101 (L=6): pstar = -1, qstar = 6, zpre = 3, osuf = 3 -> (3,2,1) is N!!
         * AHA! For staircase (L=2m): m even -> P, m odd -> N!
         */
        int k_mid = (qstar - pstar - 1) / 2; /* number of (0,1) pairs in alternating core */
        /* Wait: zpre = z_left + k_mid, osuf = o_right + k_mid! */
        /* If z_left == 0 and o_right == 0 (pure staircase): P iff k_mid is EVEN! */
        /* Wait: what if z_left > 0 or o_right > 0?! */
        /* Think: in the (zpre x osuf) grid, the cells with q_k < p_l form a Ferrers/staircase shape! */
        /* Specifically, for k < z_left, q_k < pstar < p_l for ALL l < osuf!
         * For l < o_right, p_l > qstar > q_k for ALL k < zpre!
         * For k >= z_left and l >= o_right, q_k < p_l iff (k - z_left) + (l - o_right) < k_mid!
         * WHOA!! The active region is {k < zpre, l < osuf : (k-z_left) + (l-o_right) < k_mid}!
         * On the diagonal (k-z_left)+(l-o_right) == k_mid - 1, BOTH moves exit -> N!
         *Wait: at k = zpre - 1, l < o_right: right move is BLOCKED (qstar < p_l)!
         * So the bottom-right corner (zpre-1, o_right-1) has right BLOCKED, down goes to (zpre-1, o_right) which is OUTSIDE (if k_mid==0) or ON DIAGONAL!
         */
        if (k_mid == 0) {
            /* Impossible since pstar is even and qstar is odd, so qstar - pstar >= 1, wait if qstar = pstar + 1! */
            /* If qstar == pstar + 1: k_mid = 0! Then for ALL k < zpre, l < osuf: q_k < pstar < qstar < p_l!
             * So (zpre-1, osuf-1) has BOTH right and down BLOCKED -> P!
             * So it's the SAME as Case I: (zpre ^ osuf) even!! */
            return ((zpre ^ osuf) & 1) == 0;
        }
        /* For k_mid >= 1: check parity of z_left, o_right, k_mid! */
        /* Wait: if (z_left + o_right + k_mid) is EVEN? Wait for pure staircase z_left=0,o_right=0 -> k_mid even! */
        /* Let's test if it's ((z_left + o_right + k_mid) % 2 == 0) vs something else! */
        return ((z_left + o_right + k_mid) & 1) == 0;
    }
}

int main(void) {
    int c1_tot = 0, c1_bad = 0, c2_tot = 0, c2_bad = 0;
    for (int L = 2; L <= 16; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i + 1] = (mask >> i) & 1;
            int a = is_P_star_dp(w, L);
            int b = is_P_star_formula(w, L);
            int qstar = L, pstar = -1;
            for (int i = 0; i < L; i++) if ((i & 1) == 1 && w[i] == 0) { qstar = i; break; }
            for (int i = L - 1; i >= 0; i--) if ((i & 1) == 0 && w[i] == 1) { pstar = i; break; }
            if (qstar < pstar) {
                c1_tot++;
                if (a != b) c1_bad++;
            } else {
                c2_tot++;
                if (a != b) {
                    c2_bad++;
                    if (c2_bad <= 15) {
                        printf("C2 MISMATCH L=%d w=", L);
                        for (int i = 0; i < L; i++) printf("%d", w[i]);
                        printf(" dp=%d form=%d p*=%d q*=%d\n", a, b, pstar, qstar);
                    }
                }
            }
        }
    }
    printf("Case I:  total=%d, mismatches=%d\n", c1_tot, c1_bad);
    printf("Case II: total=%d, mismatches=%d\n", c2_tot, c2_bad);
    return 0;
}
