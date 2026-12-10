# CRIM: Exact $O(r + \lambda_1)$ Characterization of $\mathcal{P}$-Positions and Proof of the Even-Rank Conjecture

Standalone, zero-dependency **Lean 4.36.0** (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`) formal proof resolving **Conjecture 1** of Ina Bašić, Eric Gottlieb, and Matjaž Krnc, *"CRIM: A Natural Game on Integer Partitions"* (`arXiv:2606.16828`; open statement formalization in `google-deepmind/formal-conjectures` PR `#9844`):

> **Theorem (`crim_p_position_even_rank`).** Every $\mathcal{P}$-position of Column-Row Impartial Merge (CRIM) has even Dyson rank $|r - \lambda_1|$.

We prove a strictly stronger result (**Theorem `crim_iff_isPStar`**): an exact, closed-form $O(r + \lambda_1)$ characterization of **all** $\mathcal{P}$-positions and $\mathcal{N}$-positions of CRIM via their binary boundary words, from which Conjecture 1 follows immediately.

---

## Main Results (`CrimEvenRank.lean`)

Encode any valid partition $m$ (list of positive integer row lengths with $r = |m|$ rows and largest part $\lambda_1 = \max(m)$) by its permutation-invariant binary boundary word
$$w = \mathrm{toWord}(m) \in \{0, 1\}^{r + \lambda_1}$$
tracing the southwest-to-northeast Young diagram rim (`0` for each east step / column, `1` for each north step / row), so $|w| = r + \lambda_1$, $w_0 = 0$, $w_{L-1} = 1$, and $|r - \lambda_1| \equiv r + \lambda_1 = L \pmod 2$.

For even $L \ge 2$, define:
- $q^*(w) = \min(\{\text{odd } i < L : w_i = 0\} \cup \{L\})$,
- $p^*(w) = \max(\{\text{even } i < L : w_i = 1\} \cup \{-1\})$ (stored in `Nat` as `pStar1 w = p* + 1`),
- $z_L(w) = \#\{\text{even } i < \min(p^*, q^*) : w_i = 0\}$,
- $o_R(w) = \#\{\text{odd } i \in (\max(p^*, q^*), L) : w_i = 1\}$,
- $k(w) = \#\{\text{even } i < L - 1 : p^* < i \land i + 1 < q^*\} = \lfloor q^*/2 \rfloor - \lfloor (p^*+2)/2 \rfloor$,
- $\Phi(w) = (z_L(w) + o_R(w) + k(w)) \bmod 2$.

Define $\mathrm{IsPStar}(w)$ by $\mathrm{IsPStar}(\varepsilon) = \top$, $\mathrm{IsPStar}(w) = \bot$ for odd $|w|$, and $\mathrm{IsPStar}(w) \iff \Phi(w) = 0$ for even $|w| \ge 2$.

| Exported Theorem | Statement | Axioms |
|---|---|---|
| `CrimEvenRank.crim_iff_isPStar` | `ValidPos m → (IsPPosition m ↔ IsPStar (toWord m)) ∧ (IsNPosition m ↔ ¬ IsPStar (toWord m))` | `[propext, Classical.choice, Quot.sound]` |
| `CrimEvenRank.crim_p_position_iff_isPStar` | `ValidPos m → (IsPPosition m ↔ IsPStar (toWord m))` | `[propext, Classical.choice, Quot.sound]` |
| `CrimEvenRank.crim_n_position_iff_not_isPStar` | `ValidPos m → (IsNPosition m ↔ ¬ IsPStar (toWord m))` | `[propext, Classical.choice, Quot.sound]` |
| `CrimEvenRank.crim_p_position_even_rank` | `ValidPos m → IsPPosition m → Even (rank m)` | `[propext, Classical.choice, Quot.sound]` |

---

## Proof Architecture

1. **Boundary-Word Move Bridge (`Part 2`):** Every row removal `m.erase a` deletes a `1`-bit (trimming trailing `0`s if it was the final bit $w_{L-1}$), every column removal `removeColumn j m` deletes a `0`-bit (trimming leading `1`s if it was the initial bit $w_0$), and conversely every such word deletion is realized by a legal CRIM move on $m$.
2. **Young-Diagram Conjugation Symmetry (`Part 3`):** For `conjWord w = w.reverse.map (!·)`, $\Phi(\mathrm{conjWord}\ w) = \Phi(w)$ identically on all even-length valid words.
3. **Theorem 1 — Even Stability & Completeness (`Part 4`):**
   - Interior moves from even $L$ produce odd length $L - 1 \notin \mathrm{IsPStar}$.
   - Every even-length top-row or left-column move flips $\Phi$ by $1$ (3-subcase proof + conjugation symmetry).
   - If $\Phi(w) = 1$, top-row and left-column moves cannot both yield odd length (otherwise $q^* \le p^* + 1$, $k = 0$, $z_L = o_R = 1 \implies \Phi(w) = 0$).
4. **Theorem 2 — Odd Completeness (`Part 5`):**
   - Extremal hooks $0^{L-1}1$ and $01^{L-1}$ move to $\varepsilon \in \mathrm{IsPStar}$.
   - For all other odd $L \ge 5$, an interior deletion (no trimming) always lands in $\mathrm{IsPStar}$:
     - **Case A ($q_L < p_R$):** one of $\{q_L + 1, L - 2, 1\}$ wins.
     - **Case B0 / B0' ($p_R = -1$ or $q_L = L$):** $L - 2$ / $1$ wins.
     - **Case B1 ($1 \le p_R < q_L \le L - 2 \implies q_L = p_R + 2$, $m = p_R + 1$):** WLOG $w_m = 1$; if $A \ge 2$, `delAt w m` and `delAt w e0` differ only at even index $e_0$, forcing $\Phi(w^{(m)}) + \Phi(w^{(e_0)}) \equiv 1 \pmod 2$; if $A = 1, B \ge 2$, `L - 2` wins; if $A = 1, B = 1$, `m` wins.
5. **Strong Induction (`Part 6`):** Every legal CRIM move strictly decreases `m.sum`, so stability + completeness yields `IsPPosition m ↔ IsPStar (toWord m)`, and hence `Even (rank m)`.

---

## Formalization Scope

- `CrimEvenRank.lean` is completely self-contained in Lean 4.36.0 `Init` (no Mathlib dependency).
- Partitions are represented as `Position := List Nat` with `ValidPos m := ∀ a ∈ m, 0 < a`, matching the `Multiset ℕ` definition in `google-deepmind/formal-conjectures` PR `#9844` up to permutation: `maxPart`, `rank`, `toWord`, and `IsPPosition` depend solely on part multiplicities and `maxPart`, and `removeColumn` / `List.erase` act identically up to permutation.

---

## Verification & Reproduction

```bash
# 1. Standalone Lean 4.36.0 kernel verification (~17s, 0 warnings, 0 sorry, 0 native_decide)
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean -DwarningAsError=true CrimEvenRank.lean

# 2. Zero-dependency independent Python verification (exact DP + word theorems + Lean axiom audit)
python3 verify.py
```

Additional exploratory C verification tools (`verify_full_proof_blueprint.c`, `pstar_search.c`, `verify_one_line_pstar.c`) confirm `0` mismatches across all `184,756` partitions in the $10 \times 10$ bounding box and all `1,048,575` non-empty valid binary boundary words of length $2 \le L \le 21$.

## License

MIT License (see `LICENSE`).
