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
    /* Print unique-win words for L = 3..13 and also test a small candidate set! */
    int shown = 0;
    for (int L = 3; L <= 13; L += 2) {
        int half = 1 << (L - 2);
        int uniq = 0;
        for (int mask = 0; mask < half; mask++) {
            int w[32], nw[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            int cnt = 0, last_win = -1;
            for (int idx = 0; idx < L; idx++) {
                int nL = del_bit(w, L, idx, nw);
                if (is_P_star(nw, nL)) { cnt++; last_win = idx; }
            }
            if (cnt == 1) {
                uniq++;
                if (L <= 11 && shown < 40) {
                    shown++;
                    printf("UNIQ L=%2d win=%2d (bit=%d) w=", L, last_win, w[last_win]);
                    for (int i = 0; i < L; i++) {
                        if (i == last_win) printf("[%d]", w[i]);
                        else printf("%d", w[i]);
                    }
                    printf("\n");
                }
            }
        }
        printf("L=%2d: total=%d, unique-win=%d\n", L, half, uniq);
    }
    return 0;
}
