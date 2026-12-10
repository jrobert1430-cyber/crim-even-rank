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

static int del_int(const int *w, int L, int idx, int *out) {
    int nL = 0;
    for (int i = 0; i < L; i++) if (i != idx) out[nL++] = w[i];
    return nL;
}

/*
 * Check our EXACT proof partition on ALL odd L=5..21 (excluding 0^{L-1}1 and 01^{L-1}):
 *   Case A (qL < pR): {qL+1, 1, L-2}  <-- we already proved 100%!
 *   Case B0 (pR == -1): {L-2}          <-- we already proved 100%!
 *   Case B0' (qL == L): {1}            <-- we already proved 100%!
 *   Case B1 (2 <= m <= L-3, where m = pR + 1 = qL - 1):
 *     Check when {1, L-2, m} all fail! What are the exact conditions on w?
 */
int main(void) {
    long long badA = 0, badB0 = 0, badB0p = 0, totB1 = 0, failB1_3 = 0, failB1_5 = 0;
    int shown = 0;
    for (int L = 5; L <= 21; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 1; mask < half - 1; mask++) {
            int w[32], nw[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;

            int qL = L, pR = -1;
            for (int i = 1; i < L; i += 2) if (w[i] == 0) { qL = i; break; }
            for (int i = L - 2; i >= 1; i -= 2) if (w[i] == 1) { pR = i; break; }

            if (qL < pR) {
                int ok = is_P_star(nw, del_int(w, L, qL + 1, nw))
                      || is_P_star(nw, del_int(w, L, 1, nw))
                      || is_P_star(nw, del_int(w, L, L - 2, nw));
                if (!ok) badA++;
            } else if (pR == -1) {
                if (!is_P_star(nw, del_int(w, L, L - 2, nw))) badB0++;
            } else if (qL == L) {
                if (!is_P_star(nw, del_int(w, L, 1, nw))) badB0p++;
            } else {
                totB1++;
                int m = pR + 1;
                int ok3 = is_P_star(nw, del_int(w, L, m, nw))
                       || is_P_star(nw, del_int(w, L, 1, nw))
                       || is_P_star(nw, del_int(w, L, L - 2, nw));
                if (!ok3) {
                    failB1_3++;
                    int A = 0, B = 0;
                    int last_e0 = -1, first_e1 = -1;
                    for (int j = 0; j < m; j += 2) if (w[j] == 0) { A++; last_e0 = j; }
                    for (int j = m + 2; j < L; j += 2) if (w[j] == 1) {
                        B++;
                        if (first_e1 < 0 && j < L - 1) first_e1 = j;
                    }
                    int ok_e0 = (last_e0 > 0) && is_P_star(nw, del_int(w, L, last_e0, nw));
                    int ok_e1 = (first_e1 > 0) && is_P_star(nw, del_int(w, L, first_e1, nw));
                    if (!ok_e0 && !ok_e1) failB1_5++;
                    if (L <= 13 && shown < 20) {
                        shown++;
                        printf("B1_FAIL3 L=%2d m=%2d wm=%d A=%d B=%d e0=%d(ok=%d) e1=%d(ok=%d) w=",
                               L, m, w[m], A, B, last_e0, ok_e0, first_e1, ok_e1);
                        for (int i = 0; i < L; i++) printf("%d", w[i]);
                        printf("\n");
                    }
                }
            }
        }
    }
    printf("Case A bad=%lld, B0 bad=%lld, B0' bad=%lld\n", badA, badB0, badB0p);
    printf("Case B1 total=%lld, fail{m,1,L-2}=%lld, fail{m,1,L-2,e0,e1}=%lld\n",
           totB1, failB1_3, failB1_5);
    return 0;
}
