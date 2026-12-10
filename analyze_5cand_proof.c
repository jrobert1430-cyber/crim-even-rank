#include <stdio.h>
#include <stdint.h>

static int is_P_star(const int *w, int L) {
    if (L == 0) return 1;
    if (L & 1) return 0;
    int qstar = L, pstar = -1;
    for (int i = 1; i < L; i += 2) if (w[i] == 0) { qstar = i; break; }
    for (int i = L - 2; i >= 0; i -= 2) if (w[i] == 1) { pstar = i; break; }
    int lo = (pstar < qstar) ? pstar : qstar;
    int hi = (pstar > qstar) ? pstar : qstar;
    int zL = 0, oR = 0, k = 0;
    for (int i = 0; i < lo; i += 2) if (w[i] == 0) zL++;
    for (int i = hi + 1; i < L; i++) if ((i & 1) && w[i] == 1) oR++;
    for (int i = 0; i + 1 < L; i += 2) if (i > pstar && i + 1 < qstar) k++;
    return ((zL + oR + k) & 1) == 0;
}

static int del_interior(const int *w, int L, int idx, int *out) {
    int nL = 0;
    for (int i = 0; i < L; i++) if (i != idx) out[nL++] = w[i];
    return nL;
}

/*
 * Check the 5-candidate interior theorem on ALL odd L=5..21 (excluding 0^{L-1}1 and 01^{L-1})!
 * Also see WHICH cases need which candidate!
 */
int main(void) {
    long long tot = 0, miss = 0;
    long long c_lo1 = 0, c_1 = 0, c_L2 = 0, c_e0 = 0, c_e1 = 0;
    long long miss_without_1_L2 = 0;
    int shown_e0 = 0, shown_1 = 0;

    for (int L = 5; L <= 21; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 1; mask < half - 1; mask++) { /* exclude all-0 and all-1 interior */
            int w[32], nw[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            tot++;

            int qL = L, pR = -1;
            for (int i = 1; i < L; i += 2) if (w[i] == 0) { qL = i; break; }
            for (int i = L - 2; i >= 1; i -= 2) if (w[i] == 1) { pR = i; break; }
            int lo = (pR < qL) ? pR : qL;
            int hi = (pR > qL) ? pR : qL;
            int last_e0 = -1;
            for (int i = 0; i < lo; i += 2) if (w[i] == 0) last_e0 = i;
            int first_e1 = -1;
            for (int i = hi + 1; i < L - 1; i++) if (((i & 1) == 0) && w[i] == 1) { first_e1 = i; break; }

            int w_lo1 = (lo >= 0 && lo + 1 < L - 1) ? is_P_star(nw, del_interior(w, L, lo + 1, nw)) : 0;
            int w_1   = is_P_star(nw, del_interior(w, L, 1, nw));
            int w_L2  = is_P_star(nw, del_interior(w, L, L - 2, nw));
            int w_e0  = (last_e0 > 0) ? is_P_star(nw, del_interior(w, L, last_e0, nw)) : 0;
            int w_e1  = (first_e1 > 0) ? is_P_star(nw, del_interior(w, L, first_e1, nw)) : 0;

            if (!w_lo1 && !w_1 && !w_L2 && !w_e0 && !w_e1) {
                miss++;
                printf("MISS L=%d w=", L);
                for (int i = 0; i < L; i++) printf("%d", w[i]);
                printf("\n");
            }
            if (w_lo1) c_lo1++;
            else if (w_1) {
                c_1++;
                if (L <= 9 && shown_1 < 10) {
                    shown_1++;
                    printf("NEED 1 (not lo+1): L=%d qL=%d pR=%d w=", L, qL, pR);
                    for (int i = 0; i < L; i++) printf("%d", w[i]);
                    printf(" w_L2=%d w_e0=%d w_e1=%d\n", w_L2, w_e0, w_e1);
                }
            }
            else if (w_L2) c_L2++;
            else if (w_e0) {
                c_e0++;
                if (L <= 11 && shown_e0 < 10) {
                    shown_e0++;
                    printf("ONLY e0: L=%d qL=%d pR=%d e0=%d w=", L, qL, pR, last_e0);
                    for (int i = 0; i < L; i++) printf("%d", w[i]);
                    printf("\n");
                }
            }
            else if (w_e1) c_e1++;

            if (!w_lo1 && !w_e0 && !w_e1) miss_without_1_L2++;
        }
    }
    printf("5-CANDIDATE INTERIOR THEOREM (L<=21): total=%lld, misses=%lld\n", tot, miss);
    printf("Breakdown (priority lo+1 -> 1 -> L-2 -> e0 -> e1): lo+1=%lld, 1=%lld, L-2=%lld, e0=%lld, e1=%lld\n",
           c_lo1, c_1, c_L2, c_e0, c_e1);
    printf("Misses without {1, L-2}: %lld\n", miss_without_1_L2);
    return 0;
}
