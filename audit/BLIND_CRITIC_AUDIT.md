# Alpöge B.6 Blind Critic Audit — DOI-82 (CRIM Even-Rank Conjecture)

- **Target Repository:** `/home/jrob1/projects/crim-even-rank` (commit `3b1ac54208c7d9a7af485b040d58e4e024b6ffb5`)
- **Target Venue:** *Electronic Journal of Combinatorics (E-JC)*
- **Audit Date:** 2026-12-11
- **Audit Verdict:** **`SIGN-OFF`** *(0 P0 blockers, 0 P1 defects, 4 P2 manuscript-drafting caveats documented below)*

---

## 1. Executive Verdict

Under an adversarial prior searching for hidden rule mismatches against Bašić, Gottlieb, and Krnc (`arXiv:2606.16828`), boundary-case failures, or subtle proof gaps in `IsPStar`, **no mathematical, rule-semantic, or Lean-kernel defect survives**.

- **Lean 4.36.0 standalone kernel check:** `CrimEvenRank.lean` (`3,013` LOC, `114` theorems, `30` defs/abbrevs, `2` inductives, `0` imports beyond `Init`) compiles cleanly with exit code `0` (`17.48s` wall; `-DwarningAsError=true` also exit `0`), `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`, `0 implemented_by`, `0 partial`. All 4 exported main theorems depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Clean-room independent verification (Shard B):** A from-scratch Python verifier written directly from the CRIM Young-diagram rules (without reading `verify.py`) confirmed **0 discrepancies** across:
  - Direct vs. conjugation-based column removal on all `1,597` partitions of size $N \le 18$;
  - Exact Sprague–Grundy nimber ($g(\lambda) = 0$) and minimax DP vs. `IsPStar` and Conjecture 1 on all `14,742` partitions of size $N \le 27$ (`4,179` $\mathcal{P}$-positions, distinct nimbers $\{0,1,2,3,4,5,6\}$, `0` odd ranks, `0` conjugation mismatches);
  - Exact minimax DP vs. `IsPStar` and Conjecture 1 on all `184,756` partitions in the $10 \times 10$ bounding box (`64,520` $\mathcal{P}$-positions, `0` mismatches, `0` odd ranks);
  - All special boundary/published families (empty partition, 1-row, 1-column, rectangles $a \times b$, squares $k \times k$, staircases $k \le 10$, 2-part partitions).
- **Repo verifier (`verify.py`):** Passed `5/5` checks (`17.66s` wall, exit code `0`).
- **Proof & non-vacuity check:** Every case of Theorem 1 (Even Stability, Flip Lemma, Even Completeness) and Theorem 2 (Odd Completeness: extremal hooks, Cases A, B0/B0', B1) was audited line-by-line against `CrimEvenRank.lean` and `PROOF_BLUEPRINT.md`, and concrete non-vacuity instantiations (`[]`, `[2, 1]`, `[3, 2, 1]`, `[3, 2]`, `[5]`, `[4, 2, 2, 1]`, and permutation invariance `[2, 1] ↔ [1, 2]`) compiled under Lean 4.36.0 (`exit 0`).

Four **P2 manuscript-drafting caveats** were identified (signed vs. unsigned Dyson rank, missing $\max(0,\cdot)$ clamp in the prose formula for $k(w)$, explicit input-model complexity $O(r + \lambda_1)$ vs. strongly polynomial $O(d)$ run-length evaluation, and minor exposition/blueprint polish) and should be incorporated into the *E-JC* manuscript.

---

## 2. Verified Bibliographic Metadata & Literature Context

### Primary Source (`arXiv:2606.16828`)
- **Authors:** Ina Bašić, Eric Gottlieb, and Matjaž Krnc
- **Title:** *CRIM: A Natural Game on Integer Partitions*
- **Identifier & Date:** `arXiv:2606.16828` [math.CO], submitted June 15, 2026
- **Game Definition (CRIM — Column-Row Impartial Merge):** An impartial, normal-play combinatorial game played on integer partitions (represented by Young diagrams), with the empty partition $\emptyset$ as the terminal $\mathcal{P}$-position. A legal move removes an arbitrary existing row or column from the Young diagram, with the remaining cells reattaching/closing up to form a single valid integer partition.
- **Published Families & Results in `arXiv:2606.16828`:** Introduces *rectairs* (generalizing rectangles and staircases) and characterizes their $\mathcal{P}/\mathcal{N}$-status; defines the *meld* operation and proves the meld of losing rectairs is losing; introduces *Odds-Are-Even (OAE)* and *Evens-Are-Odd (EAO)* partitions (proving all OAE partitions are $\mathcal{P}$-positions and characterizing losing EAO positions); determines $\mathcal{P}/\mathcal{N}$-status for staircases and for 2- and 3-part partitions; evaluates CRIM within the Conway–Gurvich–Ho classification scheme, proving CRIM is neither returnable nor domestic.
- **Conjecture 1 (Target):** *"Every losing partition has even rank."* (Here "losing" = $\mathcal{P}$-position in normal play, and "rank" = Dyson's rank $\lambda_1 - r$, largest part minus number of parts.)
- **Formalization Benchmark Reference:** Google DeepMind `formal-conjectures` PR `#9844` (open statement formalization in Lean 4 using `Multiset ℕ`).

### Standard Literature Anchors for the *E-JC* Manuscript
1. **Dyson rank:** F. J. Dyson, *"Some guesses in the theory of partitions"*, *Eureka* **8** (1944), 10–15 (defines $\operatorname{rank}(\lambda) = \lambda_1 - r \in \mathbb{Z}$).
2. **Foundational Combinatorial Game Theory:**
   - J. H. Conway, *On Numbers and Games* (Academic Press, 1976; 2nd ed. A K Peters, 2001).
   - E. R. Berlekamp, J. H. Conway, and R. K. Guy, *Winning Ways for Your Mathematical Plays* (Academic Press, 1982; 2nd ed. A K Peters, 2001–2004).
   - A. N. Siegel, *Combinatorial Game Theory*, Graduate Studies in Mathematics **146** (AMS, 2013).
3. **Conway–Gurvich–Ho Classification:** V. Gurvich and N. B. Ho (and co-authors, e.g., E. Duchêne), *"On tame, pet, domestic, and miserable impartial games"* (normal vs. misère Grundy pairs $(G, G^-)$; domestic and returnable classes).
4. **Impartial Games on Young Diagrams / Partitions:** D. Gale (1974, Chomp); M. Sato (1970, Welter's game / Young diagrams and hook formulas); Gottlieb, Krnc, Muršič, and co-authors on related Young-diagram partition games (RIT, LCTR, PNim/RNim).

---

## 3. Shard-by-Shard Adversarial Audit

### Shard A — Verbatim Rule & Conjecture-1 Equivalence

| Game Element | Paper (`arXiv:2606.16828`) | `CrimEvenRank.lean` (`file:line`) | Match Status |
|---|---|---|---|
| **Positions** | Integer partitions (finite multisets of positive integers, incl. $\emptyset$) | `Position := List Nat`, `ValidPos m := ∀ a ∈ m, 0 < a` (`CrimEvenRank.lean:22-25`) | **Exact** (up to list permutation; `toWord`, `maxPart`, `rank`, `IsMove` are permutation-invariant) |
| **Row removal** | Delete any existing row (one part) from the Young diagram | `∃ a ∈ m, n = m.erase a` (`CrimEvenRank.lean:36`) | **Exact** (`List.erase` removes one occurrence; preserves `ValidPos`, `erase_valid`) |
| **Column removal** | Delete any existing column $1 \le j \le \lambda_1$ and merge remaining columns | `∃ j, 1 ≤ j ∧ j ≤ maxPart m ∧ n = removeColumn j m` (`CrimEvenRank.lean:31-36`), decrementing all parts $a \ge j$ by 1 and dropping zeros | **Exact** (algebraically identical to transpose $\to$ remove row $j$ $\to$ transpose back; checked on 1,597 partitions) |
| **Terminal / Play Convention** | Normal play; $\emptyset$ has no legal moves and is a $\mathcal{P}$-position | Mutual inductive `IsPPosition` / `IsNPosition` (`CrimEvenRank.lean:38-46`); `IsMove [] n` is uninhabited, so `IsPPosition []` holds | **Exact** |
| **Termination / Determinacy** | Finite game (each move removes $\ge 1$ box) | `isMove_sum_lt` (`CrimEvenRank.lean:203-208`) + `crim_iff_isPStar` gives `IsPPosition m ↔ ¬ IsNPosition m` | **Exact** |
| **Rank & Evenness** | Dyson rank $\lambda_1 - r \in \mathbb{Z}$ (with $\operatorname{rank}(\emptyset) = 0$) is even | `rank m := |m.length - maxPart m| : Nat` (`CrimEvenRank.lean:49-50`), `Even n := ∃ k, n = k + k` (`CrimEvenRank.lean:53`) | **Parity-Exact** (see **P2-1** below: signed vs. unsigned terminology) |
| **Boundary Cases** | `[]` $\in \mathcal{P}$; 1-row `[k]` $\in \mathcal{N}$; 1-col `[1^r]` $\in \mathcal{N}$; square `[k^k]` $\in \mathcal{P}$ iff $k \neq 1$; conjugate symmetry $\lambda \in \mathcal{P} \iff \lambda' \in \mathcal{P}$ | All hold via `IsPStar` + `isPStar_conjWord` (`CrimEvenRank.lean:1460`) | **Exact** |
| **Conjecture-1 Implication** | Every $\mathcal{P}$-position has even rank | `crim_p_position_even_rank : ∀ m, ValidPos m → IsPPosition m → Even (rank m)` (`CrimEvenRank.lean:3000-3006`) | **Exact, zero extra hypotheses** |

**Boundary-Case Spot Checks (Manual + Lean + Python):**
- **Empty partition `[]`:** `ValidPos []` holds vacuously; `toWord [] = []`; `IsPStar []` holds; `rank [] = 0` is even.
- **Single row `[k]` ($k \ge 1$):** `toWord [k] = 0^k 1`. Removing its sole row yields `[]` $\in \mathcal{P}$, so `[k]` $\in \mathcal{N}$. Indeed, for odd $k+1$, `IsPStar` is false; for even $k+1 \ge 2$, `phi_allZero_lastOne` (`CrimEvenRank.lean:1647`) gives $\Phi = 1$.
- **Single column `[1^r]` ($r \ge 1$):** Conjugate of `[r]`; removing column $1$ yields `[]` $\in \mathcal{P}$, so `[1^r]` $\in \mathcal{N}$.
- **Squares `[k^k]`:** `toWord [k^k] = 0^k 1^k` (length $2k$). For $k = 1$, $w = 01 \implies \Phi = 1$ ($\mathcal{N}$). For $k \ge 2$, $q^* = 1$ ($w_1 = 0$), $p^* = 2k - 2$ ($w_{2k-2} = 1$), $k_{\text{val}} = 0$, $z_L = 1$ ($i=0$), $o_R = 1$ ($i=2k-1$) $\implies \Phi = 0$ ($\mathcal{P}$).
- **2-part partitions `(a, b)` ($a \ge b \ge 1$):** Clean-room DP and `IsPStar` agree that `(a, b)` $\in \mathcal{P} \iff 2 \mid a$.
- **Staircases `(k, k-1, ..., 1)`:** Boundary word is `(01)^k` of length $2k$; `p* = -1`, `q* = 2k`, `zL = oR = 0`, `kVal = k`, so $\Phi = k \bmod 2$, immediately recovering Bašić–Gottlieb–Krnc's staircase theorem ($\mathcal{P} \iff 2 \mid k$) in one line!

---

### Shard B — Clean-Room Exhaustive Brute-Force Verification

Executed `/home/jrob1/.gemini/antigravity/brain/07c8676a-bf80-4801-957e-8be04f2c3bbc/scratch/independent_audit.py` (written solely from the Young-diagram CRIM definition prior to reading `verify.py`) under `timeout 60s` (`2.27s` total wall time):

| Verification Suite | Scope | Exact Count | $\mathcal{P}$-Positions | Mismatches (`DP` vs `IsPStar`) | Odd-Rank $\mathcal{P}$-Pos | Other Checks |
|---|---|---|---|---|---|---|
| Column-move equivalence | All partitions $N \le 18$ | `1,597` | — | — | — | Direct col removal == transpose-row-transpose: `0` mismatches |
| Exact SG + Minimax DP (size) | All partitions $N \le 27$ | `14,742` | `4,179` | **`0`** | **`0`** | `(SG == 0) == is_P_dp`: `0` mismatches; conjugation invariance: `0` mismatches; nimbers $\{0..6\}$ |
| Exact Minimax DP (box) | All partitions in $10 \times 10$ box | `184,756` | `64,520` | **`0`** | **`0`** | Lean `kVal`, `zL`, `oR` Nat-arithmetic formulas vs. set definitions: `0` mismatches |
| Compact $O(d)$ RLE evaluator | All partitions in $10 \times 10$ box | `184,756` | `64,520` | **`0`** | **`0`** | Also decided `(10^18, 10^12)` in $O(1)$ |
| Repo `verify.py` (reference) | $8\times 8$ box (`12,870`), $N \le 25$ (`9,296`), words $L \le 16$ (`32,767`) | `5/5` checks | `4,538` / `2,628` | **`0`** | **`0`** | Wall time `17.66s`, exit code `0` |

---

### Shard C — Proof Completeness & Complexity Audit

1. **Boundary-Word Move Bijection (`CrimEvenRank.lean:251-1010`):**
   - `isMove_to_wordMove` (`:887`) and `wordMove_to_isMove` (`:987`) establish an exact bisimulation between `IsMove` on valid partitions and `WordMove` on valid boundary words (`delTopRow`, `delLeftCol`, interior `delAt`). Every boundary/trimming case (`count (maxPart m) = 1` vs `≥ 2`, `j = 1` vs `j ≥ 2`, deletion to `[]`) is proved without gaps.
2. **Theorem 1 — Even-Length Stability & Completeness (`CrimEvenRank.lean:1543-2007`, `PROOF_BLUEPRINT.md:60-86`):**
   - `delTopRow_flip` (`:1689`) covers all 3 subcases when `delTopRow w` has even length (`q* < p_prev`; `q* > p_prev ∧ p_prev = L - 3`; `q* > p_prev ∧ p_prev ≤ L - 5`), noting that `q* = p_prev` is impossible since `w[p_prev] = 1 ≠ 0 = w[q*]`. `delLeftCol_flip` (`:1843`) transfers this via `conjWord`.
   - `isPStar_stable` (`:1870`) and `isPStar_even_complete` (`:1907`) are completely airtight: if both `delTopRow` and `delLeftCol` yield nonempty odd-length words, then all bits in `(p*, L-1)` are `0` and all bits in `(0, q*)` are `1`, forcing `q* ≤ p* + 1` (else index `p* + 1` is both `0` and `1`), hence `k = 0, zL = 1, oR = 1 ⇒ Φ = 0`, contradicting `Φ = 1`.
3. **Theorem 2 — Odd-Length Completeness (`CrimEvenRank.lean:2008-2975`, `PROOF_BLUEPRINT.md:89-132`):**
   - Exhaustive case partition over valid odd-length words $w$:
     - Extremal hooks $0^{L-1}1$ (`delTopRow w = []`) and $01^{L-1}$ (`delLeftCol w = []`);
     - Otherwise $L \ge 5$ with an interior `0` and an interior `1`:
       - **Case B0 (`pR = -1`):** `odd_case_B0` (`:2021`), interior move `idx = L - 2`;
       - **Case B0' (`qL = L`):** conjugation mirror of `odd_case_B0`, interior move `idx = 1`;
       - **Case A (`qL < pR`):** if $A + B$ even, interior move `idx = qL + 1`; if $B$ even ($\ge 2$), `odd_case_A_right` (`:2101`), move `idx = L - 2`; if $A$ even ($\ge 2$), conjugation mirror, move `idx = 1`;
       - **Case B1 (`1 ≤ pR < qL ≤ L - 2`, forcing `qL = pR + 2`, `m = pR + 1` even):** WLOG $w_m = 1$ by `conjWord`; `odd_case_B1_true` (`:2191`) splits into $A \ge 2$ (`w^{(m)}` vs `w^{(e_0)}` flip parity — handling both $e_0 < m - 2$ and $e_0 = m - 2$, and within $e_0 = m - 2$ both $p^*(w^{(m)}) = -1$ and $p^*(w^{(m)}) \ge 2$), $A = 1 \land B \ge 2$ (`idx = L - 2`), and $A = 1 \land B = 1$ (`idx = m`, all 4 boundary cells $(m = 2 \text{ vs } m \ge 4) \times (L = m + 3 \text{ vs } L \ge m + 5)$ explicitly checked).
   - **Zero skipped or handwaved subcases.**
4. **Algorithmic Complexity Audit:**
   - On the binary boundary word $w \in \{0,1\}^{r+\lambda_1}$ (or Young diagram perimeter representation), `IsPStar` is decided in **$O(r + \lambda_1)$ time** and $O(1)$ extra space via a linear scan (note: Lean's specification uses linked `List Bool` indexing `getD` for proof simplicity, not array random access).
   - On the compact run-length / part-multiplicity encoding $\{(a_1, m_1), \dots, (a_d, m_d)\}$ ($d$ distinct part sizes / Young diagram corners), `IsPStar` is decided in **$O(d)$ arithmetic operations** (strongly polynomial in the binary encoding of $\lambda$, avoiding the pseudo-polynomial $\lambda_1$ term!).

---

### Shard D — Kernel, Hygiene & Axiom Audit

| Metric | Verified Value | Command / Anchor |
|---|---|---|
| Toolchain | `leanprover/lean4:v4.36.0` | `elan run leanprover/lean4:v4.36.0 lean CrimEvenRank.lean` |
| Compile Result & Time | Exit `0`, `17.48s` wall (`30.50s` user); `-DwarningAsError=true` Exit `0` | `verify.py` check 5 + direct run |
| File Size | `3,013` LOC (`141,373` bytes) | `CrimEvenRank.lean` |
| Declarations | `114` theorems, `30` defs/abbrevs, `2` inductives | Static AST/regex count |
| Forbidden Constructs | `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `partial`, `0` `import` | Outside comments in `CrimEvenRank.lean` |
| Exported Theorem 1 | `CrimEvenRank.crim_iff_isPStar` (`:2980`) | Axioms: `[propext, Classical.choice, Quot.sound]` |
| Exported Theorem 2 | `CrimEvenRank.crim_p_position_iff_isPStar` (`:2990`) | Axioms: `[propext, Classical.choice, Quot.sound]` |
| Exported Theorem 3 | `CrimEvenRank.crim_n_position_iff_not_isPStar` (`:2994`) | Axioms: `[propext, Classical.choice, Quot.sound]` |
| Exported Theorem 4 | `CrimEvenRank.crim_p_position_even_rank` (`:3000`) | Axioms: `[propext, Classical.choice, Quot.sound]` |
| Non-Vacuity Smoke Check | `7/7` concrete Lean examples (`[]`, `[2,1]`, `[3,2,1]`, `[3,2]`, `[5]`, `[4,2,2,1]`, perm `[2,1] ↔ [1,2]`) | Stdin Lean 4.36.0 check: `NONVAC_EXIT=0` (`16s`) |

---

## 4. P2 Caveats & Actionable Checklist for Drafting the *E-JC* Manuscript

No P0 or P1 issues exist. Address the following **four P2 points** while writing the *E-JC* manuscript to preempt referee nitpicks:

1. **P2-1 (Signed vs. Unsigned Dyson Rank):** Define Dyson's rank in the manuscript using Dyson's (1944) standard **signed** convention $\operatorname{rank}(\lambda) := \lambda_1 - r \in \mathbb{Z}$ (with $\operatorname{rank}(\emptyset) := 0$). Note immediately that $\operatorname{rank}(\lambda) \equiv |\lambda_1 - r| \equiv \lambda_1 + r = |w(\lambda)| \pmod 2$, and explain in the formalization remark that `CrimEvenRank.lean:49-50` defines `rank : Position → Nat` as $|r - \lambda_1|$, which has identical parity.
2. **P2-2 (Missing $\max(0, \cdot)$ Clamp in Prose Formula for $k(w)$):** In `README.md:22` and the comment at `CrimEvenRank.lean:1052`, the prose expression $\lfloor q^*/2 \rfloor - \lfloor (p^* + 2)/2 \rfloor$ relies implicitly on Lean's truncating `Nat` subtraction and is negative in $\mathbb{Z}$ whenever $q^* < p^* + 2$ (e.g., $w = 001011$ gives $0 - 3 = -3 \neq 0$). In the *E-JC* paper, always write:
   $$k(w) = \#\{\text{even } i < L - 1 : p^*(w) < i \text{ and } i + 1 < q^*(w)\} = \max\!\left(0,\, \left\lfloor \frac{q^*(w)}{2} \right\rfloor - \left\lfloor \frac{p^*(w) + 2}{2} \right\rfloor\right).$$
3. **P2-3 (Explicit Input-Model Complexity — $O(r + \lambda_1)$ and $O(d)$):** Clarify that evaluating $\mathrm{IsPStar}$ takes $O(r + \lambda_1)$ time and $O(1)$ space on the binary boundary word (linear in Young-diagram semi-perimeter), and add a short remark/corollary showing that on the compact part-multiplicity encoding $\{(a_i, m_i)\}_{i=1}^d$ ($d$ distinct part sizes), the same invariant evaluates in **$O(d)$ arithmetic operations** (strongly polynomial in the binary encoding length of $\lambda$). Avoid implying that Lean's linked-list `toWord`/`countRange` specification itself runs in $O(r + \lambda_1)$.
4. **P2-4 (Exposition Polish from `PROOF_BLUEPRINT.md`):**
   - In Theorem 1 (Even Completeness), explicitly state that all bits in $(p^*, L-1)$ are `0` and all bits in $(0, q^*)$ are `1`, with $p^* \ge 2$ and $q^* \le L - 3$.
   - In Theorem 2, Case B1 ($A \ge 2, e_0 = m - 2$), display both subcases $p^*(w^{(m)}) = -1$ and $p^*(w^{(m)}) \ge 2$ explicitly (as in `CrimEvenRank.lean:2402-2446`).
   - In Theorem 2, Case B1 ($A = 1, B = 1$), replace the informal scratch-pad note in `PROOF_BLUEPRINT.md:128-129` with a clean 4-row table over $(m = 2 \text{ vs. } m \ge 4) \times (L = m + 3 \text{ vs. } L \ge m + 5)$.
   - Include a brief corollary showing how `IsPStar` immediately recovers Bašić–Gottlieb–Krnc's characterizations of rectangles ($a \ge 2, b \ge 2, 2 \mid (a + b)$), staircases ($2 \mid k$), and 2-part partitions ($2 \mid \lambda_1$).
   - Note explicitly in the formalization remark that `Position := List Nat` with `ValidPos` models `Multiset ℕ` up to permutation (since `toWord` depends only on `maxPart` and `m.count`).
