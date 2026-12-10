# Complete Proof Blueprint — CRIM Even-Rank Conjecture (`arXiv:2606.16828`, Conjecture 1)

**Target:** Prove Conjecture 1 of Ina Bašić, Eric Gottlieb, and Matjaž Krnc, *"CRIM: A Natural Game on Integer Partitions"* (`arXiv:2606.16828`; `google-deepmind/formal-conjectures` PR `#9844`, open statement only, `0` solving PRs):
> Every $\mathcal{P}$-position of Column-Row Impartial Merge (CRIM) has even Dyson rank.

We actually prove a **stronger theorem**: an exact $O(r + \lambda_1)$ closed-form characterization of **all** $\mathcal{P}$-positions of CRIM, from which the Even-Rank Conjecture follows immediately.

---

## 1. Exact Partition ↔ Binary Boundary Word Representation

Represent a CRIM position as an unordered list `m : List Nat` with `∀ a ∈ m, 0 < a` (matching `Multiset ℕ` in PR `#9844` up to permutation; `toWord` depends only on `maxPart m` and `m.count k`, hence is automatically permutation-invariant).

- `maxPart (m : List Nat) : Nat := m.foldl max 0`
- `toWord (m : List Nat) : List Bool := (List.range (maxPart m)).flatMap (fun i => false :: List.replicate (m.count (i + 1)) true)`

Properties (for valid `m` with `∀ a ∈ m, 0 < a`):
1. `toWord [] = []`.
2. If `m ≠ []`, let `c = maxPart m > 0` and `r = m.length > 0`. Then `w = toWord m` has:
   - `w.length = c + r ≥ 2`,
   - `w[0] = false` (`0`), `w[L - 1] = true` (`1`),
   - `w.count false = c`, `w.count true = r`,
   - **Dyson rank parity:** `Even |r - c| ↔ Even (r + c) ↔ Even w.length`.
3. **CRIM Moves in Word Coordinates:**
   - **Row removal (`m.erase a`, `a ∈ m`):**
     - Decrements `count a m` by 1.
     - If `a < c` or `count c m ≥ 2`: deletes one interior `true` (index `< L - 1`) without changing length beyond `-1` (NO trimming).
     - If `a = c` and `count c m = 1`: deletes the final `true` at `L - 1` and strips all newly exposed trailing `false`s (yielding `[]` if no `true` remains).
   - **Column removal (`removeColumn j m`, `1 ≤ j ≤ c`):**
     - If `j ≥ 2`: deletes the `j`-th `false` (an interior `false` at index `> 0`, NO trimming).
     - If `j = 1`: deletes `w[0] = false` and strips all newly exposed leading `true`s (yielding `[]` if no `false` remains).
   - **Converse (Realizability):** Every single-bit deletion at index `idx ∈ [0, L)` (with trailing-`0` trim if `idx = L - 1`, leading-`1` trim if `idx = 0`, NO trim if `0 < idx < L - 1`) is realized by a legal CRIM move on `m` (`m.erase a` if `w[idx] = true`, `removeColumn j m` if `w[idx] = false`)!

---

## 2. Exact One-Line Closed-Form Predicate `IsPStar`

For a valid boundary word `w : List Bool` (either `[]`, or `L ≥ 2` with `w[0] = false, w[L - 1] = true`):
- `IsPStar [] = True`
- If `w.length` is odd: `IsPStar w = False`
- If `L = w.length ≥ 2` is **even**:
  - `q*(w) = min ({ i < L | i % 2 = 1 ∧ w[i] = false } ∪ {L})`
  - `p*(w) = max ({ i < L | i % 2 = 0 ∧ w[i] = true } ∪ {-1})`  *(in `Nat`: store `p* + 1`, i.e., `0` if none, `i + 1` if found!)*
  - `zL(w) = #{ i < min(p*, q*) | i % 2 = 0 ∧ w[i] = false }`
  - `oR(w) = #{ i ∈ (max(p*, q*), L) | i % 2 = 1 ∧ w[i] = true }`
  - `k(w)  = #{ i < L - 1 | i % 2 = 0 ∧ p* < i ∧ i + 1 < q* }`
  - `Φ(w) = (zL(w) + oR(w) + k(w)) % 2`
  - **`IsPStar w ↔ Φ(w) = 0`.**

### Mirror Symmetry (Young-Diagram Conjugation)
Define `conjWord w := (w.reverse).map (! ·)`.
For even `L ≥ 2`:
- `q*(conjWord w) = L - 1 - p*(w)` and `p*(conjWord w) = L - 1 - q*(w)`.
- `zL(conjWord w) = oR(w)`, `oR(conjWord w) = zL(w)`, `k(conjWord w) = k(w)`.
- Hence **`Φ(conjWord w) = Φ(w)`** identically!
- Top-row deletion on `w` corresponds to left-column deletion on `conjWord w`; deleting interior index `idx` on `w` corresponds to deleting `L - 1 - idx` on `conjWord w`.

---

## 3. Theorem 1 — Even-Length Stability & Completeness

Let `w` have even length `L ≥ 2`, `w[0] = false`, `w[L - 1] = true`.

### 3a. Top-Row Flip Lemma
Let `w'` be the result of top-row deletion (`idx = L - 1`, strip trailing `0`s):
- If `w' = []` (so `w = 0^{L-1} 1`): then `p*(w) = -1`; if `L = 2` then `q* = 2, zL = 0, oR = 0, k = 1 ⇒ Φ(w) = 1`; if `L ≥ 4` then `q* = 1, zL = 0, oR = 1, k = 0 ⇒ Φ(w) = 1`.
- If `w'` has odd length (previous `1` at even index): `¬ IsPStar w'`.
- If `w'` has **even** length `L' = p_prev + 1` (previous `1` at odd index `p_prev ≤ L - 3`):
  Then `w[i] = false` for all `i ∈ (p_prev, L - 1)`, so `p*(w') = p*(w) < p_prev`.
  - **Subcase 1 (`q*(w) < p_prev`):** `q*(w') = q*(w)`, `zL` and `k` unchanged, `oR(w') = oR(w) - 1` (only `L - 1` removed) ⇒ `Φ(w') = 1 - Φ(w)`.
  - **Subcase 2 (`q*(w) > p_prev` and `p_prev = L - 3`):** `q*(w) = L`, `q*(w') = L' = L - 2`, `zL` and `oR` (= 0) unchanged, `k(w') = k(w) - 1` (pair `(L-2, L-1)` removed) ⇒ `Φ(w') = 1 - Φ(w)`.
  - **Subcase 3 (`q*(w) > p_prev` and `p_prev ≤ L - 5`):** `w[p_prev + 2] = false` (odd), so `q*(w) = p_prev + 2` while `q*(w') = L' = p_prev + 1`. Since `p_prev` is odd, for even `i`: `i + 1 < p_prev + 2 ↔ i + 1 < p_prev + 1`, so `k(w') = k(w)`; `zL` unchanged; `oR(w) = 1` (only `L - 1`) while `oR(w') = 0` ⇒ `Φ(w') = 1 - Φ(w)`.

By mirror symmetry (`conjWord`), the exact same Flip Lemma holds for left-column deletion (`idx = 0`)!

### 3b. Stability (`IsPStar w → ∀ move w', ¬ IsPStar w'`)
- Interior moves give odd length `L - 1 ⇒ ¬ IsPStar`.
- Top-row and left-column moves cannot yield `[]` (since `Φ(0^{L-1}1) = Φ(01^{L-1}) = 1 ≠ 0`), and if even-length they flip `Φ` from `0` to `1`.

### 3c. Even Completeness (`Φ(w) = 1 → ∃ move w', IsPStar w'`)
Suppose neither top-row nor left-column move lands in `IsPStar`. Then neither exits to `[]` (so `p* ≥ 0` or some odd `1` exists, etc.) AND neither yields even length (since even length would flip `Φ = 1` to `0`!).
- Top-row yields odd length ⇒ previous `1` before `L - 1` is at an EVEN index, which must be `p*(w) ≥ 0`, AND there is NO odd `1` in `(p*, L - 1)`.
- Left-col yields odd length ⇒ next `0` after `0` is at an ODD index, which must be `q*(w) < L`, AND there is NO even `0` in `(0, q*)`.
- Then `q* ≤ p* + 1` (otherwise `p* + 1 < q*` would be odd with `w[p* + 1] = true`, contradicting no odd `1` in `(p*, L - 1)`!).
- Hence `k(w) = 0`, `zL(w) = 1` (only `0`), `oR(w) = 1` (only `L - 1`), so `Φ(w) = (1 + 1 + 0) % 2 = 0`, contradicting `Φ(w) = 1`!

---

## 4. Theorem 2 — Odd-Length Completeness (`L` odd `→ ∃ move w', IsPStar w'`)

Let `w` have odd length `L ≥ 3`, `w[0] = false`, `w[L - 1] = true`.
- If `w = 0^{L-1} 1`: top-row deletion gives `[] ∈ IsPStar`.
- If `w = 0 1^{L-1}`: left-column deletion gives `[] ∈ IsPStar`.
- Otherwise (`L ≥ 5` odd, at least two `0`s and two `1`s), define:
  - `qL = min ({ odd j < L | w[j] = false } ∪ {L})`
  - `pR = max ({ odd j < L | w[j] = true } ∪ {-1})`
  Note `qL ≠ pR` (since `w[qL] = 0, w[pR] = 1`). All moves below are **interior deletions** (`0 < idx < L - 1`, NO trimming!).

### Case A: `qL < pR` (so `1 ≤ qL ≤ pR - 2 ≤ L - 4`)
Let `A = #{ even j < qL | w[j] = false } ≥ 1`, `B = #{ even j > pR | w[j] = true } ≥ 1`.
1. Delete `idx = qL + 1` (interior, strictly between `qL` and `pR`):
   `q* = qL < pR - 1 = p*`, `zL = A`, `oR = B`, `k = 0` ⇒ `Φ = (A + B) % 2`.
   If `A + B` is even, **`qL + 1` wins**!
2. If `A + B` is odd, then either `B` is even (`≥ 2`) or `A` is even (`≥ 2`):
   - If `B` is even (`≥ 2`): there exists an even `j ∈ (pR, L - 2)` with `w[j] = true`. Let `j_max` be the largest such. Delete **`idx = L - 2`**:
     `q* = qL < pR < j_max = p*`, `zL = A`, `oR = 1` (every odd `r ∈ (j_max, L - 2)` has `r > pR ⇒ w[r] = 0`, so only final bit `L - 2` counts!), `k = 0` ⇒ `Φ = (A + 1) % 2 = 0`!
   - If `A` is even (`≥ 2`): mirror symmetry (`conjWord`) ⇒ **`idx = 1` wins**!

### Case B0: `pR = -1` (all odd indices are `0`, `qL = 1`)
Since `w ≠ 0^{L-1} 1`, there exists an even `j ∈ [2, L - 3]` with `w[j] = true`; let `j_max` be the largest.
Delete **`idx = L - 2`**: `q* = 1 < j_max = p*`, `zL = 1` (only `0`), `oR = 1` (only `L - 2`), `k = 0` ⇒ `Φ = 0`!

### Case B0': `qL = L` (all odd indices are `1`, `pR = L - 2`)
Mirror of B0 (`conjWord`) ⇒ **`idx = 1` wins**!

### Case B1: `1 ≤ pR < qL ≤ L - 2`
Since every odd index is either `0` (`≥ qL`) or `1` (`≤ pR`), **`qL = pR + 2`**!
Let `m = pR + 1 = qL - 1` (even, `2 ≤ m ≤ L - 3`).
Every odd index `< m` is `1`; every odd index `> m` is `0`.
Let `A = #{ even j < m | w[j] = false } ≥ 1`, `B = #{ even j > m | w[j] = true } ≥ 1`.
By mirror symmetry (`conjWord` flips `w[m]` and swaps `A ↔ B`), **WLOG `w[m] = true`**!
1. **Subcase `A ≥ 2`:** Let `e0 = max { even j < m | w[j] = false }` (`2 ≤ e0 ≤ m - 2`).
   Observe `w[e0] = 0` and `w[j] = 1` for ALL `j ∈ (e0, m]`, so **`w^{(m)}` and `w^{(e0)}` are bit-for-bit identical at every index except `e0`** (where `w^{(m)}[e0] = 0`, `w^{(e0)}[e0] = 1`), and both have `1` on `(e0, m - 1]` and `0` on all even indices `≥ m`!
   - `q*` is identical in both words (since `e0` is even!) and `q* ≥ m + 1 > m - 2`.
   - If `e0 ≤ m - 4`: `p* = m - 2` in both words; `oR` and `k` are identical; `zL(w^{(m)}) = zL(w^{(e0)}) + 1` ⇒ **`Φ(w^{(m)}) + Φ(w^{(e0)}) ≡ 1 (mod 2)`**!
   - If `e0 = m - 2`: `p*(w^{(e0)}) = m - 2`, while `p*(w^{(m)}) < m - 2`. Every even `i ∈ (p*(w^{(m)}), m - 2]` is `0` in `w^{(m)}`: let there be `d ≥ 1` such even indices. Moving `p*` from `m - 2` down to `p*(w^{(m)})` leaves `oR` unchanged (since `q* ≥ m + 1 > m - 2`), decreases `zL` by `d - 1`, and increases `k` by `d` (each such even `i` satisfies `i + 1 ≤ m - 1 < m + 1 ≤ q*`) ⇒ `Φ(w^{(m)}) - Φ(w^{(e0)}) = -(d - 1) + d = +1` ⇒ **`Φ(w^{(m)}) + Φ(w^{(e0)}) ≡ 1 (mod 2)`**!
   - Hence **one of `{m, e0}` ALWAYS wins!**
2. **Subcase `A = 1, B = 1`:** `w = 0 1^{m-1} 1 0^{L-2-m} 1`. Delete **`idx = m`**: `w^{(m)} = 0 1^{m-1} 0^{L-2-m} 1` has `p* = m - 2` (if `m ≥ 4`) or `p* = 0`? Wait: if `m = 2`, `w^{(2)} = 0 1 0^{L-4} 1`: `p* = -1, q* = 3` (if `L ≥ 7`, `zL = 0, oR = 1, k = 1 ⇒ Φ = 0`!) or if `L = 5` (`w = 01101`, `w^{(2)} = 0101`: `p* = -1, q* = 4, zL = 0, oR = 0, k = 2 ⇒ Φ = 0`!)!
   *(Good catch checking `m = 2`! For `m = 2`, `w^{(2)} = 0 1 0^{L-4} 1`: `p* = -1`; if `L = 5`, `q* = 4, k = 2, zL = oR = 0 ⇒ Φ = 0`; if `L ≥ 7`, `q* = 3, k = 1, zL = 0, oR = 1 ⇒ Φ = 0`! For `m ≥ 4`, `p* = m - 2`, `q* = m + 1` (if `L ≥ m + 5`) with `k = 0, zL = 1, oR = 1 ⇒ Φ = 0`, OR if `L = m + 3`, `w^{(m)} = 0 1^{m-1} 0 1` has `p* = m - 2, q* = L - 1 = m + 2`, `zL = 1, oR = 0, k = 1 ⇒ Φ = 0`! All sub-cases give `Φ = 0`!)*
3. **Subcase `A = 1, B ≥ 2`:** There exists an even `j ∈ (m, L - 2)` with `w[j] = true`; let `j_max` be the largest. Delete **`idx = L - 2`**:
   Since `m + 1 < j_max < L - 2`, `q* = m + 1 < j_max = p*`, `zL = A = 1` (since `w[m] = 1`!), `oR = 1` (only `L - 2`), `k = 0` ⇒ `Φ = (1 + 1 + 0) % 2 = 0`!

---

## 5. Main Theorem (Strong Induction on `m.sum` or `m.length + maxPart m`)
Every CRIM move strictly decreases `m.sum` (Wait: `m.erase a` decreases `m.sum` by `a ≥ 1`, and `removeColumn j m` decreases `m.sum` by `#{a ∈ m | j ≤ a} ≥ 1` since `j ≤ maxPart m`!).
By strong induction on `m.sum`:
- `IsPStar (toWord m) ↔ IsPPosition m`
- `¬ IsPStar (toWord m) ↔ IsNPosition m`
- **`IsPPosition m → Even (rank m)`** (Conjecture 1 of `arXiv:2606.16828`, QED!).

## Empirical Verification (`verify_full_proof_blueprint.c`, `gcc -O3`, `frontier_calls == 0`)
- All `349,525` even-length words (`L ≤ 20`): `bad_stab = 0, bad_comp = 0, bad_flip = 0`.
- All `699,050` odd-length words (`L ≤ 21`): `bad_odd = 0, bad_xor_e0 = 0, bad_xor_e1 = 0`.
- All `184,756` partitions in `10 × 10` box (`pstar_search.c`): `IsPStar` matches exact CRIM game DP with `0` mismatches.
