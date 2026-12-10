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

/*
 * TEST SUPER-CLEAN CANDIDATE SET OF SIZE <= 6!
 * Look at ANY odd-length word w[0..L-1] (L>=3 odd, w[0]=0, w[L-1]=1):
 *   1. Endpoints: 0 (left col), L-1 (top row)
 *   2. Near-endpoints: 1, L-2
 *   3. Interior flips:
 *        qL = first odd 0 (or L), pR = last odd 1 (or -1)
 *        last_e0 = max { even i < min(qL,pR) : w[i]=0 } (if > 0)
 *        first_e1 = min { even i > max(qL,pR) : w[i]=1 } (if < L-1)
 *        mid = qL + 1 (if qL < pR) or pR + 1 (if pR < qL and pR >= 0)
 * Let's test ablation of EACH candidate on L <= 19!
 */
int main(void) {
    const char *names[9] = {"0", "L-1", "1", "L-2", "qL", "pR", "lo+1", "last_e0", "first_e1"};
    for (int drop = -1; drop < 9; drop++) {
        long long miss = 0;
        for (int L = 3; L <= 19; L += 2) {
            int half = 1 << (L - 2);
            for (int mask = 0; mask < half; mask++) {
                int w[32], nw[32];
                w[0] = 0; w[L-1] = 1;
                for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;

                int qL = L, pR = -1;
                for (int i = 1; i < L; i += 2) if (w[i] == 0) { qL = i; break; }
                for (int i = L - 2; i >= 1; i -= 2) if (w[i] == 1) { pR = i; break; }
                int lo = (pR < qL) ? pR : qL;
                int hi = (pR > qL) ? pR : qL;
                int last_e0 = -1;
                for (int i = 0; i < lo; i += 2) if (w[i] == 0) last_e0 = i;
                int first_e1 = -1;
                for (int i = hi + 1; i < L - 1; i++) if (((i & 1) == 0) && w[i] == 1) { first_e1 = i; break; }

                int cands[9] = {
                    0,
                    L - 1,
                    1,
                    L - 2,
                    (qL < L) ? qL : -1,
                    (pR > 0) ? pR : -1,
                    (lo >= 0 && lo + 1 < L - 1) ? (lo + 1) : -1,
                    (last_e0 > 0) ? last_e0 : -1,
                    (first_e1 > 0) ? first_e1 : -1
                };
                int hit = 0;
                for (int k = 0; k < 9; k++) {
                    if (k == drop || cands[k] < 0) continue;
                    int nL = del_bit(w, L, cands[k], nw);
                    if (is_P_star(nw, nL)) { hit = 1; break; }
                }
                if (!hit) miss++;
            }
        }
        printf("Drop %-8s -> misses = %lld\n", drop < 0 ? "NONE" : names[drop], miss);
    }
    return 0;
}
