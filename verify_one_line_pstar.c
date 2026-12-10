#include <stdio.h>
#include <stdint.h>

static int is_P_star_dp(const int *w, int L) {
    if (L == 0) return 1;
    if (L & 1) return 0;
    int qpos[64], ppos[64], c = 0, r = 0;
    for (int i = 0; i < L; i++) {
        if (w[i] == 0) qpos[c++] = i;
        else ppos[r++] = i;
    }
    for (int i = 0; i < r / 2; i++) { int t = ppos[i]; ppos[i] = ppos[r-1-i]; ppos[r-1-i] = t; }
    uint8_t dp[65][65];
    for (int i = r; i >= 0; i--) {
        for (int j = c; j >= 0; j--) {
            if (i == r || j == c || qpos[j] > ppos[i]) { dp[i][j] = 1; continue; }
            if (((ppos[i] - qpos[j]) & 1) == 0) { dp[i][j] = 0; continue; }
            int win = 0;
            if (i + 1 == r || ppos[i+1] < qpos[j]) win = 1;
            else if (((ppos[i+1] - qpos[j]) & 1) == 1 && dp[i+1][j]) win = 1;
            if (!win) {
                if (j + 1 == c || qpos[j+1] > ppos[i]) win = 1;
                else if (((ppos[i] - qpos[j+1]) & 1) == 1 && dp[i][j+1]) win = 1;
            }
            dp[i][j] = (uint8_t)(win ? 0 : 1);
        }
    }
    return dp[0][0];
}

static int is_P_star_oneline(const int *w, int L) {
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

int main(void) {
    long long tot = 0, bad = 0;
    for (int L = 2; L <= 20; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            int a = is_P_star_dp(w, L);
            int b = is_P_star_oneline(w, L);
            tot++;
            if (a != b) {
                bad++;
                if (bad <= 10) {
                    printf("MISMATCH L=%d w=", L);
                    for (int i = 0; i < L; i++) printf("%d", w[i]);
                    printf(" dp=%d oneline=%d\n", a, b);
                }
            }
        }
    }
    printf("ONE-LINE P* FORMULA (L <= 20): total=%lld, mismatches=%lld\n", tot, bad);
    return 0;
}
