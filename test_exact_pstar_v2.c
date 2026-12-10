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

/*
 * HYPOTHESIS FOR COMPLETE CLOSED-FORM P*(w) (L even, w[0]=0, w[L-1]=1):
 *   q* = min { odd i : w[i] = 0 }  (or L if none)
 *   p* = max { even i : w[i] = 1 } (or -1 if none)
 *   zpre = #{ i < q* : w[i] = 0 }  (= # even 0s before q*)
 *   osuf = #{ i > p* : w[i] = 1 }  (= # odd 1s after p*)
 *
 *   1. If q* <= p* + 1 (no even 0s AND no odd 1s strictly between p* and q*; note p*>=0, q*<L):
 *        P*(w)  <=>  (zpre + osuf) is EVEN!
 *   2. If p* < q* - 1:
 *      Notice:
 *        - If p* == -1, q* == L (pure staircase): P* <=> (L/2) is EVEN  (note zpre=osuf=L/2, so zpre+osuf is even, wait: L/2 = m0!)
 *        - If p* == -1, q* < L: zL=0, oR >= 1, m0 = (q*+1)/2 >= 1.
 *            From table: P* <=> (oR + m0) is ODD? Check: oR=0,m0=1 -> P=1; oR=1,m0=0 -> P=1; oR=0,m0=0 -> P=0; oR=1,m0=1 -> P=0!
 *            Wait: zpre = m0, osuf = oR + (m0 - 1), so zpre + osuf = oR + 2*m0 - 1! Wait no, that doesn't depend on m0!
 *            WAIT: look at the table:
 *              hp=0 hq=0: m0%2==0 -> 1, m0%2==1 -> 0  (i.e. (zL + oR + m0) % 2 == 0)
 *              hp=0 hq=1: (oR + m0) % 2 == 1 -> 1!    (i.e. (zL + oR + m0) % 2 == 1)
 *              hp=1 hq=0: (zL + m1) % 2 == 1 -> 1!    (note m1 = m0 + 1, so (zL + m0) % 2 == 0! wait: hp=1 hq=0 has m0=0,m1=1 -> P=1, zL=1,m0=0,m1=1 -> P=0 => (zL + m0) % 2 == 0? NO: zL=0,m0=1,m1=0 -> P=0! Yes, (zL + m0) % 2 == 0, i.e. (zL + oR + m1) % 2 == 1!)
 *              hp=1 hq=1 (m0 >= 1): let's check exact table!
 */
int main(void) {
    int table[2][2][2][2][4]; /* [hp][hq][zL%2][oR%2][m0==0 ? 0 : (m0%2 ? 1 : 2)] */
    int seen[2][2][2][2][4] = {0};
    int conflict = 0;
    for (int L = 2; L <= 18; L += 2) {
        int half = 1 << (L - 2);
        for (int mask = 0; mask < half; mask++) {
            int w[32];
            w[0] = 0; w[L-1] = 1;
            for (int i = 0; i < L - 2; i++) w[i+1] = (mask >> i) & 1;
            int qstar = L, pstar = -1;
            for (int i = 0; i < L; i++) if ((i & 1) == 1 && w[i] == 0) { qstar = i; break; }
            for (int i = L - 1; i >= 0; i--) if ((i & 1) == 0 && w[i] == 1) { pstar = i; break; }
            if (qstar < pstar) continue;
            int dp = is_P_star_dp(w, L);
            int hp = (pstar >= 0);
            int hq = (qstar < L);
            int zL = 0, oR = 0, m0 = 0;
            for (int i = 0; i < L; i++) {
                if ((i & 1) == 0 && w[i] == 0) {
                    if (i < pstar) zL++;
                    else if (i < qstar) m0++;
                }
                if ((i & 1) == 1 && w[i] == 1 && i > qstar) oR++;
            }
            int mb = (m0 == 0) ? 0 : ((m0 & 1) ? 1 : 2);
            if (seen[hp][hq][zL&1][oR&1][mb] && table[hp][hq][zL&1][oR&1][mb] != dp) {
                conflict++;
                if (conflict <= 10)
                    printf("CONFLICT hp=%d hq=%d zL=%d oR=%d m0=%d dp=%d vs %d\n",
                           hp, hq, zL, oR, m0, dp, table[hp][hq][zL&1][oR&1][mb]);
            }
            seen[hp][hq][zL&1][oR&1][mb] = 1;
            table[hp][hq][zL&1][oR&1][mb] = dp;
        }
    }
    printf("Total conflicts (L <= 18, all Case II): %d\n", conflict);
    for (int hp = 0; hp < 2; hp++)
      for (int hq = 0; hq < 2; hq++)
        for (int mb = 0; mb < 3; mb++)
          for (int z = 0; z < 2; z++)
            for (int o = 0; o < 2; o++)
              if (seen[hp][hq][z][o][mb])
                printf("hp=%d hq=%d mb=%d zL%%2=%d oR%%2=%d -> P*=%d\n",
                       hp, hq, mb, z, o, table[hp][hq][z][o][mb]);
    return 0;
}
