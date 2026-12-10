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

static int del_bit(const int *w, int L, int idx, int *out) {
    int nL = 0;
    for (int i = 0; i < L; i++) if (i != idx) out[nL++] = w[i];
    if (idx == L - 1) {
        while (nL > 0 && out[nL - 1] == 0) nL--;
        int has1 = 0; for (int i = 0; i < nL; i++) if (out[i] == 1) { has1 = 1; break; }
        if (!has1) return 0;
    } else if (idx == 0) {
        int s = 0; while (s < nL && out[s] == 1) s++;
        if (s == nL) return 0;
        nL -= s; for (int i = 0; i < nL; i++) out[i] = out[i + s];
        int has0 = 0; for (int i = 0; i < nL; i++) if (out[i] == 0) { has0 = 1; break; }
        if (!has0) return 0;
    }
    return nL;
}

int main(void) {
    long long tot = 0, miss = 0;
    int shown = 0;
    for (int L = 3; L <= 21; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32], nw[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            tot++;

            int qL = L, pR = -1;
            for (int i = 1; i < L; i += 2) if (w[i] == 0) { qL = i; break; }
            for (int i = L - 2; i >= 1; i -= 2) if (w[i] == 1) { pR = i; break; }
            int lo = (pR < qL) ? pR : qL;
            int hi = (pR > qL) ? pR : qL;

            /* Find last even 0 < lo, and first even 1 > hi */
            int last_e0 = -1;
            for (int i = 0; i < lo; i += 2) if (w[i] == 0) last_e0 = i;
            int first_e1 = -1;
            for (int i = hi + 1; i < L - 1; i++) if (((i & 1) == 0) && w[i] == 1) { first_e1 = i; break; }

            /* Candidate set: {0, 1, L-2, L-1, qL, pR, lo+1, last_e0, first_e1} */
            int cands[12], nc = 0;
            cands[nc++] = 0;
            cands[nc++] = L - 1;
            cands[nc++] = 1;
            cands[nc++] = L - 2;
            if (qL < L) cands[nc++] = qL;
            if (pR > 0) cands[nc++] = pR;
            if (lo >= 0 && lo + 1 < L - 1) cands[nc++] = lo + 1;
            if (last_e0 > 0) cands[nc++] = last_e0;
            if (first_e1 > 0) cands[nc++] = first_e1;

            int hit = 0;
            for (int ci = 0; ci < nc; ci++) {
                int nL = del_bit(w, L, cands[ci], nw);
                if (is_P_star(nw, nL)) { hit = 1; break; }
            }
            if (!hit) {
                miss++;
                if (shown < 15) {
                    shown++;
                    printf("MISS L=%d qL=%d pR=%d w=", L, qL, pR);
                    for (int i = 0; i < L; i++) printf("%d", w[i]);
                    printf(" wins:");
                    for (int idx = 0; idx < L; idx++) {
                        int nL = del_bit(w, L, idx, nw);
                        if (is_P_star(nw, nL)) printf(" %d", idx);
                    }
                    printf("\n");
                }
            }
        }
    }
    printf("UNIVERSAL 9-CANDIDATE RULE (L<=21): total=%lld, misses=%lld\n", tot, miss);
    return 0;
}
