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

/* Exact closed-form analysis of Case II (p* < q*)!
 * Let z_L = #{even i < p* : w[i]=0} (0 if p*=-1)
 * Let o_R = #{odd i > q* : w[i]=1} (0 if q*=L)
 * Between p* and q*, even indices are ALL 0, odd indices are ALL 1!
 * Let m_0 = #{even i in (p*, q*)}, m_1 = #{odd i in (p*, q*)}.
 * Wait:
 *   If p*=-1, q*=L:  (0,1),(2,3),...,(L-2,L-1) => m_0 = m_1 = L/2.  Pure staircase!
 *     Grid is {(k,l) : k+l < m_0}, exits on k+l = m_0 - 1 (all N!).
 *     So (k,l) is P iff (m_0 - 1 - k - l) is ODD => at (0,0), P iff m_0 is EVEN!
 *   If p*=-1, q*<L:  p*=-1, q* odd => even in (-1,q*) are 0,2,...,q*-1 (count m_0=(q*+1)/2),
 *     odd in (-1,q*) are 1,3,...,q*-2 (count m_1=(q*-1)/2 = m_0 - 1).
 *     Notice: z_L=0, o_R >= 1 (since L-1 > q*).
 *     At l = b-1 (the lowest 1 in P, which is at index 1 if m_1>=1 or >q* if m_1=0):
 *       down move ALWAYS exits to empty (since p*=-1)!
 *     At k = a-1 (index q*-1): for l < o_R (p_l > q*), right move is BLOCKED!
 *       For l >= o_R (p_l < q*), q_{a-1} = q*-1 > p_l so ALREADY EXITED!
 *     WAIT: let's just print the exact (z_L, o_R, m_0, m_1, p*>=0, q*<L) -> dp table!
 */
int main(void) {
    int table[2][2][2][2][2][2]; /* [has_p][has_q][z_L%2][o_R%2][m_0%2][m_1%2] */
    int seen[2][2][2][2][2][2] = {0};
    int conflict = 0;
    for (int L = 2; L <= 16; L += 2) {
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
            int zL = 0, oR = 0, m0 = 0, m1 = 0;
            for (int i = 0; i < L; i++) {
                if ((i & 1) == 0 && w[i] == 0) {
                    if (i < pstar) zL++;
                    else if (i < qstar) m0++;
                }
                if ((i & 1) == 1 && w[i] == 1) {
                    if (i > qstar) oR++;
                    else if (i > pstar) m1++;
                }
            }
            int v = seen[hp][hq][zL&1][oR&1][m0&1][m1&1];
            if (v && table[hp][hq][zL&1][oR&1][m0&1][m1&1] != dp) {
                if (conflict < 10)
                    printf("CONFLICT hp=%d hq=%d zL=%d oR=%d m0=%d m1=%d dp=%d vs %d\n",
                           hp, hq, zL, oR, m0, m1, dp, table[hp][hq][zL&1][oR&1][m0&1][m1&1]);
                conflict++;
            }
            seen[hp][hq][zL&1][oR&1][m0&1][m1&1] = 1;
            table[hp][hq][zL&1][oR&1][m0&1][m1&1] = dp;
        }
    }
    printf("Total parity-table conflicts in Case II (L<=16): %d\n", conflict);
    for (int hp = 0; hp < 2; hp++)
      for (int hq = 0; hq < 2; hq++)
        for (int z = 0; z < 2; z++)
          for (int o = 0; o < 2; o++)
            for (int m0 = 0; m0 < 2; m0++)
              for (int m1 = 0; m1 < 2; m1++)
                if (seen[hp][hq][z][o][m0][m1])
                  printf("hp=%d hq=%d zL%%2=%d oR%%2=%d m0%%2=%d m1%%2=%d -> P*=%d\n",
                         hp, hq, z, o, m0, m1, table[hp][hq][z][o][m0][m1]);
    return 0;
}
