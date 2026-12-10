#include <stdio.h>
#include <stdint.h>

static int phi(const int *w, int L) {
    /* L >= 2 even, w[0]=0, w[L-1]=1 */
    int qstar = L, pstar = -1;
    for (int i = 1; i < L; i += 2) if (w[i] == 0) { qstar = i; break; }
    for (int i = L - 2; i >= 0; i -= 2) if (w[i] == 1) { pstar = i; break; }
    int lo = (pstar < qstar) ? pstar : qstar;
    int hi = (pstar > qstar) ? pstar : qstar;
    int zL = 0, oR = 0, k = 0;
    for (int i = 0; i < lo; i += 2) if (w[i] == 0) zL++;
    for (int i = hi + 1; i < L; i++) if ((i & 1) && w[i] == 1) oR++;
    for (int i = 0; i + 1 < L; i += 2) if (i > pstar && i + 1 < qstar) k++;
    return (zL + oR + k) & 1;
}

static int is_P_star(const int *w, int L) {
    if (L == 0) return 1;
    if (L & 1) return 0;
    return phi(w, L) == 0;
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
    /* 1. Check Even Stability + Even Completeness for all even L = 2..20 */
    long long even_tot = 0, bad_stab = 0, bad_comp = 0, bad_flip = 0;
    for (int L = 2; L <= 20; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32], nw[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            even_tot++;
            int p = phi(w, L);
            int nL_top = del_bit(w, L, L - 1, nw);
            int top_P = is_P_star(nw, nL_top);
            if (nL_top > 0 && (nL_top % 2 == 0) && phi(nw, nL_top) == p) bad_flip++;
            int nL_left = del_bit(w, L, 0, nw);
            int left_P = is_P_star(nw, nL_left);
            if (nL_left > 0 && (nL_left % 2 == 0) && phi(nw, nL_left) == p) bad_flip++;
            if (p == 0 && (top_P || left_P)) bad_stab++;
            if (p == 1 && !(top_P || left_P)) bad_comp++;
        }
    }
    printf("EVEN L<=20 (tot=%lld): bad_stab=%lld, bad_comp=%lld, bad_flip=%lld\n",
           even_tot, bad_stab, bad_comp, bad_flip);

    /* 2. Check Exact Deterministic Odd Proof Blueprint for all odd L = 3..21 */
    long long odd_tot = 0, bad_odd = 0, bad_xor_e0 = 0, bad_xor_e1 = 0;
    for (int L = 3; L <= 21; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32], nw[32], nw2[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            odd_tot++;
            if (mask == 0) {
                /* 0^{L-1}1 -> top row -> empty */
                if (!is_P_star(nw, del_bit(w, L, L - 1, nw))) bad_odd++;
                continue;
            }
            if (mask == half - 1) {
                /* 01^{L-1} -> left col -> empty */
                if (!is_P_star(nw, del_bit(w, L, 0, nw))) bad_odd++;
                continue;
            }
            int qL = L, pR = -1;
            for (int i = 1; i < L; i += 2) if (w[i] == 0) { qL = i; break; }
            for (int i = L - 2; i >= 1; i -= 2) if (w[i] == 1) { pR = i; break; }

            int chosen = -1;
            if (qL < pR) {
                int A = 0, B = 0;
                for (int j = 0; j < qL; j += 2) if (w[j] == 0) A++;
                for (int j = pR + 1; j < L; j += 2) if (w[j] == 1) B++;
                if (((A + B) & 1) == 0) chosen = qL + 1;
                else if ((B & 1) == 0) chosen = L - 2;
                else chosen = 1;
            } else if (pR == -1) {
                chosen = L - 2;
            } else if (qL == L) {
                chosen = 1;
            } else {
                int m = pR + 1;
                int A = 0, B = 0, e0 = -1, e1 = -1;
                for (int j = 0; j < m; j += 2) if (w[j] == 0) { A++; e0 = j; }
                for (int j = m + 2; j < L; j += 2) if (w[j] == 1) {
                    B++;
                    if (e1 < 0 && j < L - 1) e1 = j;
                }
                if (w[m] == 1) {
                    if (A >= 2) {
                        int p1 = phi(nw, del_bit(w, L, m, nw));
                        int p2 = phi(nw2, del_bit(w, L, e0, nw2));
                        if ((p1 ^ p2) != 1) bad_xor_e0++;
                        chosen = (p1 == 0) ? m : e0;
                    } else if (B == 1) {
                        chosen = m;
                    } else {
                        chosen = L - 2;
                    }
                } else {
                    if (B >= 2) {
                        int p1 = phi(nw, del_bit(w, L, m, nw));
                        int p2 = phi(nw2, del_bit(w, L, e1, nw2));
                        if ((p1 ^ p2) != 1) bad_xor_e1++;
                        chosen = (p1 == 0) ? m : e1;
                    } else if (A == 1) {
                        chosen = m;
                    } else {
                        chosen = 1;
                    }
                }
            }
            int nL = del_bit(w, L, chosen, nw);
            if (!is_P_star(nw, nL)) bad_odd++;
        }
    }
    printf("ODD  L<=21 (tot=%lld): bad_odd=%lld, bad_xor_e0=%lld, bad_xor_e1=%lld\n",
           odd_tot, bad_odd, bad_xor_e0, bad_xor_e1);
    return 0;
}
