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

/* Delete bit idx from w[0..L-1] (w[0]=0, w[L-1]=1) with CRIM trimming */
static int del_bit(const int *w, int L, int idx, int *out) {
    int nL = 0;
    for (int i = 0; i < L; i++) if (i != idx) out[nL++] = w[i];
    if (idx == L - 1) {
        while (nL > 0 && out[nL - 1] == 0) nL--;
        /* if all removed -> empty */
        int has1 = 0;
        for (int i = 0; i < nL; i++) if (out[i] == 1) { has1 = 1; break; }
        if (!has1) return 0;
    } else if (idx == 0) {
        int s = 0;
        while (s < nL && out[s] == 1) s++;
        if (s == nL) return 0;
        nL -= s;
        for (int i = 0; i < nL; i++) out[i] = out[i + s];
        int has0 = 0;
        for (int i = 0; i < nL; i++) if (out[i] == 0) { has0 = 1; break; }
        if (!has0) return 0;
    }
    return nL;
}

/*
 * Check candidate move set on ALL odd-length words L=3..19!
 * Specifically, check:
 *   Move 0: idx = 0 (left col)
 *   Move L-1: idx = L-1 (top row)
 *   Move qL: idx = qL (first odd 0)
 *   Move pR: idx = pR (last odd 1)
 *   Move qL+1 (if qL+1 < L-1)
 *   Move pR-1 (if pR-1 > 0)
 *   Wait: what if we ONLY allow moves from a tiny O(1) candidate list?!
 */
int main(void) {
    long long tot = 0, no_win = 0, miss_small = 0;
    int shown = 0;
    for (int L = 3; L <= 19; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32], nw[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            tot++;
            int any = 0;
            for (int idx = 0; idx < L; idx++) {
                int nL = del_bit(w, L, idx, nw);
                if (is_P_star(nw, nL)) { any = 1; break; }
            }
            if (!any) {
                no_win++;
                printf("COUNTEREXAMPLE!! L=%d w=", L);
                for (int i = 0; i < L; i++) printf("%d", w[i]);
                printf("\n");
            }
            /* Test tiny candidate set: {0, L-1, qL, qL-1, qL+1, pR, pR-1, pR+1} */
            int qL = L, pR = -1;
            for (int i = 1; i < L; i += 2) if (w[i] == 0) { qL = i; break; }
            for (int i = L - 2; i >= 1; i -= 2) if (w[i] == 1) { pR = i; break; }
            int cands[12], nc = 0;
            cands[nc++] = 0;
            cands[nc++] = L - 1;
            if (qL < L) {
                cands[nc++] = qL;
                if (qL - 1 > 0) cands[nc++] = qL - 1;
                if (qL + 1 < L - 1) cands[nc++] = qL + 1;
            }
            if (pR > 0) {
                cands[nc++] = pR;
                if (pR - 1 > 0) cands[nc++] = pR - 1;
                if (pR + 1 < L - 1) cands[nc++] = pR + 1;
            }
            int hit = 0;
            for (int ci = 0; ci < nc; ci++) {
                int nL = del_bit(w, L, cands[ci], nw);
                if (is_P_star(nw, nL)) { hit = 1; break; }
            }
            if (!hit) {
                miss_small++;
                if (shown < 20) {
                    shown++;
                    printf("MISS_SMALL L=%d qL=%d pR=%d w=", L, qL, pR);
                    for (int i = 0; i < L; i++) printf("%d", w[i]);
                    printf(" wins_at:");
                    for (int idx = 0; idx < L; idx++) {
                        int nL = del_bit(w, L, idx, nw);
                        if (is_P_star(nw, nL)) printf(" %d", idx);
                    }
                    printf("\n");
                }
            }
        }
    }
    printf("Odd-length L<=19: total=%lld, no_win=%lld, miss_small=%lld\n", tot, no_win, miss_small);
    return 0;
}
