/-!
# CRIM: Exact Characterization of P-Positions and Proof of the Even-Rank Conjecture

Proves Conjecture 1 of Ina Bašić, Eric Gottlieb, and Matjaž Krnc,
*"CRIM: A Natural Game on Integer Partitions"* (`arXiv:2606.16828`):
every `P`-position of Column-Row Impartial Merge (CRIM) has even Dyson rank.

We establish a stronger theorem: an exact closed-form `O(r + λ₁)` characterization
`IsPStar` of all CRIM `P`-positions via their binary boundary words, from which
the Even-Rank Conjecture follows immediately.

Standalone Lean 4.36.0 (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`).
-/

namespace CrimEvenRank

/-! ## Part 1: CRIM Game Definitions & Abstract Characterization Principle -/

/-- A CRIM position is a finite list of positive integers (row lengths of a Young diagram).
All game invariants proved here depend only on `maxPart` and part multiplicities,
so `Position` faithfully models `Multiset Nat`. -/
abbrev Position := List Nat

/-- Validity invariant: every part is strictly positive. -/
def ValidPos (m : Position) : Prop := ∀ a ∈ m, 0 < a

/-- Largest part `λ₁` of a partition (`0` for the empty partition). -/
def maxPart (m : Position) : Nat := m.foldl max 0

/-- Remove column `j` (1-indexed): every part `a ≥ j` loses 1 cell, and parts dropping to `0` vanish. -/
def removeColumn (j : Nat) (m : Position) : Position :=
  (m.map fun a => if j ≤ a then a - 1 else a).filter (0 < ·)

/-- Legal one-step CRIM moves: remove a row (`m.erase a`) or remove an existing column (`1 ≤ j ≤ maxPart m`). -/
def IsMove (m n : Position) : Prop :=
  (∃ a ∈ m, n = m.erase a) ∨ (∃ j, 1 ≤ j ∧ j ≤ maxPart m ∧ n = removeColumn j m)

mutual
  /-- A `P`-position: every legal move leads to an `N`-position. -/
  inductive IsPPosition : Position → Prop
    | intro (m : Position) (h : ∀ n, IsMove m n → IsNPosition n) : IsPPosition m

  /-- An `N`-position: some legal move leads to a `P`-position. -/
  inductive IsNPosition : Position → Prop
    | intro (m n : Position) (hn : IsMove m n) (h : IsPPosition n) : IsNPosition m
end

/-- Dyson rank `|r - λ₁|` of a partition (`r = m.length`, `λ₁ = maxPart m`). -/
def rank (m : Position) : Nat :=
  if m.length ≥ maxPart m then m.length - maxPart m else maxPart m - m.length

/-- Standard evenness predicate on `Nat`. -/
def Even (n : Nat) : Prop := ∃ k, n = k + k

theorem even_iff_mod2 (n : Nat) : Even n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨k, rfl⟩; omega
  · intro h; exact ⟨n / 2, by omega⟩

theorem even_rank_iff_even_sum (m : Position) :
    Even (rank m) ↔ (m.length + maxPart m) % 2 = 0 := by
  rw [even_iff_mod2]
  unfold rank
  split <;> omega

/-! ### Basic `maxPart`, `ValidPos`, and `sum` descent lemmas -/

theorem foldl_max_ge (l : List Nat) (acc : Nat) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left acc x) (ih (max acc x))

theorem foldl_max_mem_le (l : List Nat) (acc a : Nat) (ha : a ∈ l) : a ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases ha with
    | head => exact Nat.le_trans (Nat.le_max_right acc a) (foldl_max_ge xs (max acc a))
    | tail _ h => exact ih (max acc x) h

theorem foldl_max_le_of_all (l : List Nat) (acc b : Nat) (hacc : acc ≤ b)
    (hl : ∀ a ∈ l, a ≤ b) : l.foldl max acc ≤ b := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hacc, hl x (List.mem_cons_self)⟩
    · intro a ha; exact hl a (List.mem_cons_of_mem x ha)

theorem mem_le_maxPart {m : Position} {a : Nat} (ha : a ∈ m) : a ≤ maxPart m :=
  foldl_max_mem_le m 0 a ha

theorem maxPart_le_of_all {m : Position} {b : Nat} (h : ∀ a ∈ m, a ≤ b) : maxPart m ≤ b :=
  foldl_max_le_of_all m 0 b (Nat.zero_le b) h

theorem maxPart_eq_zero_iff {m : Position} (hm : ValidPos m) : maxPart m = 0 ↔ m = [] := by
  constructor
  · intro h0
    cases m with
    | nil => rfl
    | cons x xs =>
      have hx : 0 < x := hm x List.mem_cons_self
      have hle : x ≤ maxPart (x :: xs) := mem_le_maxPart List.mem_cons_self
      omega
  · rintro rfl; rfl

theorem maxPart_mem_of_ne_nil {m : Position} (hm : ValidPos m) (hne : m ≠ []) :
    maxPart m ∈ m := by
  suffices ∀ (l : List Nat) (acc : Nat), (∀ a ∈ l, 0 < a) →
      (l.foldl max acc = acc ∨ l.foldl max acc ∈ l) by
    rcases this m 0 hm with h0 | hmem
    · exfalso; exact hne ((maxPart_eq_zero_iff hm).mp h0)
    · exact hmem
  intro l
  induction l with
  | nil => intro acc _; exact Or.inl rfl
  | cons x xs ih =>
    intro acc hpos
    simp only [List.foldl_cons]
    have hxs : ∀ a ∈ xs, 0 < a := fun a ha => hpos a (List.mem_cons_of_mem x ha)
    rcases ih (max acc x) hxs with h | h
    · rw [h]
      by_cases hle : acc ≤ x
      · right; rw [Nat.max_eq_right hle]; exact List.mem_cons_self
      · left; rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
    · exact Or.inr (List.mem_cons_of_mem x h)

theorem list_sum_erase {m : Position} {a : Nat} (ha : a ∈ m) :
    (m.erase a).sum + a = m.sum := by
  induction m with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.erase_cons, List.sum_cons]
    by_cases hax : x = a
    · subst hax
      simp; omega
    · have hax' : (x == a) = false := beq_false_of_ne hax
      simp [hax']
      have ha' : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      have := ih ha'
      omega

theorem removeColumn_valid (j : Nat) (m : Position) : ValidPos (removeColumn j m) := by
  intro a ha
  unfold removeColumn at ha
  rw [List.mem_filter] at ha
  exact of_decide_eq_true ha.2

theorem erase_valid {m : Position} (hm : ValidPos m) (a : Nat) : ValidPos (m.erase a) := by
  intro x hx
  exact hm x (List.mem_of_mem_erase hx)

theorem isMove_valid {m n : Position} (hm : ValidPos m) (h : IsMove m n) : ValidPos n := by
  rcases h with ⟨a, _, rfl⟩ | ⟨j, _, _, rfl⟩
  · exact erase_valid hm a
  · exact removeColumn_valid j m

theorem removeColumn_sum_le (j : Nat) (m : Position) : (removeColumn j m).sum ≤ m.sum := by
  induction m with
  | nil => simp [removeColumn]
  | cons x xs ih =>
    unfold removeColumn
    unfold removeColumn at ih
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    split <;> split <;> try simp only [List.sum_cons]
    all_goals omega

theorem removeColumn_sum_lt {j : Nat} {m : Position} (hj1 : 1 ≤ j) (hjm : j ≤ maxPart m)
    (hm : ValidPos m) : (removeColumn j m).sum < m.sum := by
  have hne : m ≠ [] := by
    rintro rfl; simp [maxPart] at hjm; omega
  have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hne
  suffices ∀ (l : List Nat), (∃ x ∈ l, j ≤ x) → (removeColumn j l).sum < l.sum by
    exact this m ⟨maxPart m, hmem, hjm⟩
  intro l
  induction l with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons x xs ih =>
    rintro ⟨y, hy, hjy⟩
    unfold removeColumn
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    cases hy with
    | head =>
      have hle := removeColumn_sum_le j xs
      unfold removeColumn at hle
      simp only [hjy, ↓reduceIte]
      split
      · simp only [List.sum_cons]; omega
      · omega
    | tail _ hy' =>
      have hlt := ih ⟨y, hy', hjy⟩
      unfold removeColumn at hlt
      split <;> split <;> try simp only [List.sum_cons]
      all_goals omega

theorem isMove_sum_lt {m n : Position} (hm : ValidPos m) (h : IsMove m n) : n.sum < m.sum := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨j, hj1, hjm, rfl⟩
  · have hpos := hm a ha
    have hsum := list_sum_erase ha
    omega
  · exact removeColumn_sum_lt hj1 hjm hm

/-- Abstract strong-induction principle for impartial games: any predicate `P`
that is stable (no move from `P` to `P`) and complete (every non-`P` has a move to `P`)
coincides exactly with `IsPPosition`. -/
theorem crim_characterization_of_invariant (P : Position → Prop)
    (hStable : ∀ m, ValidPos m → P m → ∀ n, IsMove m n → ¬ P n)
    (hComplete : ∀ m, ValidPos m → ¬ P m → ∃ n, IsMove m n ∧ P n) :
    ∀ m, ValidPos m → (IsPPosition m ↔ P m) ∧ (IsNPosition m ↔ ¬ P m) := by
  suffices ∀ k m, m.sum < k → ValidPos m → (IsPPosition m ↔ P m) ∧ (IsNPosition m ↔ ¬ P m) by
    intro m hm; exact this (m.sum + 1) m (Nat.lt_succ_self _) hm
  intro k
  induction k with
  | zero => intro m hlt _; omega
  | succ k ih =>
    intro m hlt hm
    have hsub : ∀ n, IsMove m n → (IsPPosition n ↔ P n) ∧ (IsNPosition n ↔ ¬ P n) := by
      intro n hmn
      exact ih n (Nat.lt_of_lt_of_le (isMove_sum_lt hm hmn) (Nat.le_of_lt_succ hlt))
        (isMove_valid hm hmn)
    constructor
    · constructor
      · intro hp
        cases hp with
        | intro _ hall =>
          by_cases hPm : P m
          · exact hPm
          · rcases hComplete m hm hPm with ⟨n, hmn, hPn⟩
            have hNn := hall n hmn
            exact False.elim (((hsub n hmn).2.mp hNn) hPn)
      · intro hPm
        exact IsPPosition.intro m (fun n hmn => (hsub n hmn).2.mpr (hStable m hm hPm n hmn))
    · constructor
      · intro hn
        cases hn with
        | intro _ n hmn hPn =>
          have hP := (hsub n hmn).1.mp hPn
          intro hPm
          exact hStable m hm hPm n hmn hP
      · intro hnPm
        rcases hComplete m hm hnPm with ⟨n, hmn, hPn⟩
        exact IsNPosition.intro m n hmn ((hsub n hmn).1.mpr hPn)

/-! ## Part 2: Binary Boundary Word Representation & Word-Move Bridge -/

/-- Recursive builder for the binary boundary word of a partition up to column `c`. -/
def toWordAux (m : Position) : Nat → List Bool
  | 0 => []
  | c + 1 => toWordAux m c ++ (false :: List.replicate (m.count (c + 1)) true)

/-- Binary boundary word of a partition `m`. -/
def toWord (m : Position) : List Bool := toWordAux m (maxPart m)

/-- Total bit access (`false` out of bounds). -/
def bit (w : List Bool) (i : Nat) : Bool := w.getD i false

/-- Valid boundary word: either empty, or length `≥ 2` starting with `false` and ending with `true`. -/
def ValidWord (w : List Bool) : Prop :=
  w = [] ∨ (2 ≤ w.length ∧ bit w 0 = false ∧ bit w (w.length - 1) = true)

/-- Delete index `idx` from a list (no trimming). -/
def delAt (w : List Bool) (idx : Nat) : List Bool :=
  w.take idx ++ w.drop (idx + 1)

/-- Strip leading `true`s. -/
def trimLeadingTrue : List Bool → List Bool
  | true :: xs => trimLeadingTrue xs
  | xs => xs

/-- Strip trailing `false`s. -/
def trimTrailingFalse (w : List Bool) : List Bool :=
  (w.reverse.dropWhile (· == false)).reverse

/-- Top-row move on a nonempty boundary word: drop the final bit and trim trailing `false`s. -/
def delTopRow (w : List Bool) : List Bool :=
  trimTrailingFalse (w.take (w.length - 1))

/-- Left-column move on a nonempty boundary word: drop the initial bit and trim leading `true`s. -/
def delLeftCol (w : List Bool) : List Bool :=
  trimLeadingTrue (w.drop 1)

/-- Word-level CRIM moves. -/
def WordMove (w w' : List Bool) : Prop :=
  w ≠ [] ∧
    (w' = delTopRow w ∨ w' = delLeftCol w ∨
      ∃ idx, 0 < idx ∧ idx + 1 < w.length ∧ w' = delAt w idx)

/-! ### Helper lemmas for `List.count` and `toWordAux` -/

theorem count_eq_zero_of_not_mem {l : List Nat} {k : Nat} (h : k ∉ l) : l.count k = 0 :=
  List.count_eq_zero.mpr h

theorem sum_counts_eq_length (m : Position) (c : Nat) (hm : ValidPos m)
    (hc : ∀ a ∈ m, a ≤ c) :
    ((List.range c).map (fun i => m.count (i + 1))).sum = m.length := by
  induction m with
  | nil =>
    have h0 : ∀ n, ((List.range n).map (fun _ => 0)).sum = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ihn => rw [List.range_succ, List.map_append, List.sum_append]; simp [ihn]
    simpa using h0 c
  | cons x xs ih =>
    have hxpos : 0 < x := hm x List.mem_cons_self
    have hxle : x ≤ c := hc x List.mem_cons_self
    have ih' := ih (fun a ha => hm a (List.mem_cons_of_mem x ha))
      (fun a ha => hc a (List.mem_cons_of_mem x ha))
    have hstep : ∀ n, ((List.range n).map (fun i => (x :: xs).count (i + 1))).sum =
        ((List.range n).map (fun i => xs.count (i + 1))).sum + (if x ≤ n then 1 else 0) := by
      intro n
      induction n with
      | zero => simp [Nat.not_le_of_gt hxpos]
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.sum_append,
            List.map_append, List.sum_append, ihn]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.count_cons, Nat.add_zero]
        by_cases hxn : x = n + 1
        · subst hxn
          have h1 : (n + 1 == n + 1) = true := beq_iff_eq.mpr rfl
          have h2 : ¬ (n + 1 ≤ n) := by omega
          have h3 : n + 1 ≤ n + 1 := Nat.le_refl _
          simp only [h1, h2, h3, ↓reduceIte, Nat.add_zero]
          omega
        · have h1 : (x == n + 1) = false := beq_false_of_ne hxn
          have hiff : (x ≤ n + 1) ↔ (x ≤ n) := by omega
          simp [h1, hiff]
          omega
    rw [hstep c, ih']
    simp [hxle]

theorem toWordAux_length (m : Position) (c : Nat) :
    (toWordAux m c).length = c + ((List.range c).map (fun i => m.count (i + 1))).sum := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [toWordAux, List.length_append, List.length_cons, List.length_replicate,
      List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega

theorem toWord_length {m : Position} (hm : ValidPos m) :
    (toWord m).length = maxPart m + m.length := by
  unfold toWord
  rw [toWordAux_length, sum_counts_eq_length m (maxPart m) hm (fun a ha => mem_le_maxPart ha)]

theorem toWord_nil_iff {m : Position} (hm : ValidPos m) : toWord m = [] ↔ m = [] := by
  constructor
  · intro h
    have hlen := toWord_length hm
    rw [h] at hlen
    cases m with
    | nil => rfl
    | cons x xs => simp at hlen
  · rintro rfl; rfl

theorem bit_getD_lt {w : List Bool} {i : Nat} (hi : i < w.length) :
    bit w i = w[i] := by
  unfold bit
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem bit_append_left {u v : List Bool} {i : Nat} (hi : i < u.length) :
    bit (u ++ v) i = bit u i := by
  rw [bit_getD_lt (by rw [List.length_append]; omega), bit_getD_lt hi, List.getElem_append_left hi]

theorem bit_append_right {u v : List Bool} {i : Nat} (hge : u.length ≤ i) (hi : i < u.length + v.length) :
    bit (u ++ v) i = bit v (i - u.length) := by
  rw [bit_getD_lt (by rw [List.length_append]; omega),
      bit_getD_lt (by omega), List.getElem_append_right hge]

theorem toWordAux_head_false (m : Position) (c : Nat) (hc : 0 < c) :
    bit (toWordAux m c) 0 = false := by
  induction c with
  | zero => omega
  | succ c ih =>
    simp only [toWordAux]
    cases c with
    | zero => simp [toWordAux, bit]
    | succ c' =>
      have hpos : 0 < (toWordAux m (c' + 1)).length := by
        rw [toWordAux_length]; omega
      rw [bit_append_left hpos]
      exact ih (by omega)

theorem toWord_valid {m : Position} (hm : ValidPos m) : ValidWord (toWord m) := by
  by_cases hnil : m = []
  · left; subst hnil; rfl
  · right
    have hcpos : 0 < maxPart m := by
      have hne : maxPart m ≠ 0 := fun h => hnil ((maxPart_eq_zero_iff hm).mp h)
      omega
    have hmlen : 0 < m.length := by
      cases m with
      | nil => exact absurd rfl hnil
      | cons _ _ => simp
    have hlen : (toWord m).length = maxPart m + m.length := toWord_length hm
    refine ⟨by omega, toWordAux_head_false m (maxPart m) hcpos, ?_⟩
    have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hnil
    have hcnt : 0 < m.count (maxPart m) := List.count_pos_iff.mpr hmem
    unfold toWord
    cases hc : maxPart m with
    | zero => omega
    | succ c' =>
      rw [hc] at hcnt
      simp only [toWordAux]
      have hblen : (toWordAux m c' ++ false :: List.replicate (m.count (c' + 1)) true).length =
          (toWordAux m c').length + (1 + m.count (c' + 1)) := by
        simp; omega
      rw [bit_append_right (by omega) (by simp)]
      have hidx : (toWordAux m c' ++ false :: List.replicate (m.count (c' + 1)) true).length - 1 -
          (toWordAux m c').length = m.count (c' + 1) := by omega
      rw [hidx]
      rw [bit_getD_lt (by simp)]
      cases hcnt' : m.count (c' + 1) with
      | zero => omega
      | succ k => simp

theorem even_rank_iff_even_toWord_length {m : Position} (hm : ValidPos m) :
    Even (rank m) ↔ (toWord m).length % 2 = 0 := by
  rw [even_rank_iff_even_sum, toWord_length hm]; omega

/-! ### Exact count formulas for `m.erase` and `removeColumn` -/

theorem count_erase_nat (m : Position) (a k : Nat) :
    (m.erase a).count k = if k = a then m.count a - 1 else m.count k := by
  induction m with
  | nil =>
    split <;> simp
  | cons x xs ih =>
    simp only [List.erase_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte, List.count_cons]
      by_cases hka : k = x
      · subst hka; simp
      · have hne : (x == k) = false := beq_false_of_ne (Ne.symm hka)
        simp [hka, hne]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp [hne, List.count_cons, ih]
      by_cases hka : k = a
      · subst hka; simp [hxa]
      · simp [hka]

theorem count_removeColumn (j : Nat) (m : Position) (k : Nat) (hk : 0 < k) :
    (removeColumn j m).count k =
      if k + 1 < j then m.count k
      else if k + 1 = j then m.count k + m.count (k + 1)
      else m.count (k + 1) := by
  induction m with
  | nil =>
    unfold removeColumn; simp
  | cons x xs ih =>
    unfold removeColumn
    unfold removeColumn at ih
    simp only [List.map_cons, List.filter_cons]
    by_cases hjx : j ≤ x
    · simp only [hjx, ↓reduceIte]
      by_cases hx1 : 0 < x - 1
      · simp [hx1, List.count_cons, ih]
        split <;> try split
        all_goals (by_cases h1 : x = k <;> by_cases h2 : x = k + 1 <;> by_cases h3 : x - 1 = k <;> simp_all <;> omega)
      · simp [hx1, List.count_cons, ih]
        split <;> try split
        all_goals (by_cases h1 : x = k <;> by_cases h2 : x = k + 1 <;> simp_all <;> omega)
    · simp only [hjx, ↓reduceIte]
      by_cases hx0 : 0 < x
      · simp [hx0, List.count_cons, ih]
        split <;> try split
        all_goals (by_cases h1 : x = k <;> by_cases h2 : x = k + 1 <;> simp_all <;> omega)
      · simp [hx0, List.count_cons, ih]
        split <;> try split
        all_goals (by_cases h1 : x = k <;> by_cases h2 : x = k + 1 <;> simp_all <;> omega)

theorem toWordAux_congr {m n : Position} {c : Nat}
    (h : ∀ k, 1 ≤ k → k ≤ c → m.count k = n.count k) :
    toWordAux m c = toWordAux n c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [toWordAux]
    rw [ih (fun k h1 h2 => h k h1 (Nat.le_succ_of_le h2)), h (c + 1) (by omega) (Nat.le_refl _)]

theorem toWordAux_zeros_suffix {m : Position} {c1 c2 : Nat} (hle : c1 ≤ c2)
    (hz : ∀ k, c1 < k → k ≤ c2 → m.count k = 0) :
    toWordAux m c2 = toWordAux m c1 ++ List.replicate (c2 - c1) false := by
  induction c2 with
  | zero =>
    have : c1 = 0 := by omega
    subst this; rfl
  | succ c2 ih =>
    by_cases heq : c1 = c2 + 1
    · subst heq; simp
    · have hle' : c1 ≤ c2 := by omega
      simp only [toWordAux]
      rw [hz (c2 + 1) (by omega) (Nat.le_refl _), List.replicate_zero]
      rw [ih hle' (fun k h1 h2 => hz k h1 (Nat.le_succ_of_le h2))]
      have hsub : c2 + 1 - c1 = (c2 - c1) + 1 := by omega
      rw [hsub, List.replicate_succ', List.append_assoc]

theorem trimTrailingFalse_append_false (w : List Bool) :
    trimTrailingFalse (w ++ [false]) = trimTrailingFalse w := by
  unfold trimTrailingFalse
  simp

theorem trimTrailingFalse_append_replicate_false (w : List Bool) (k : Nat) :
    trimTrailingFalse (w ++ List.replicate k false) = trimTrailingFalse w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', ← List.append_assoc, trimTrailingFalse_append_false, ih]

theorem trimTrailingFalse_append_true (w : List Bool) :
    trimTrailingFalse (w ++ [true]) = w ++ [true] := by
  unfold trimTrailingFalse
  simp

theorem trimTrailingFalse_toWord {m : Position} (hm : ValidPos m) :
    trimTrailingFalse (toWord m) = toWord m := by
  by_cases hnil : m = []
  · subst hnil; rfl
  · have hcpos : 0 < maxPart m := by
      have hne : maxPart m ≠ 0 := fun h => hnil ((maxPart_eq_zero_iff hm).mp h)
      omega
    have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hnil
    have hcnt : 0 < m.count (maxPart m) := List.count_pos_iff.mpr hmem
    unfold toWord
    cases hc : maxPart m with
    | zero => omega
    | succ c' =>
      rw [hc] at hcnt
      simp only [toWordAux]
      cases hcnt' : m.count (c' + 1) with
      | zero => omega
      | succ r =>
        rw [List.replicate_succ']
        have : toWordAux m c' ++ false :: (List.replicate r true ++ [true]) =
            (toWordAux m c' ++ false :: List.replicate r true) ++ [true] := by simp
        rw [this, trimTrailingFalse_append_true]

theorem delAt_append_left {u v : List Bool} {idx : Nat} (hi : idx < u.length) :
    delAt (u ++ v) idx = delAt u idx ++ v := by
  unfold delAt
  rw [List.take_append_of_le_length (Nat.le_of_lt hi),
      List.drop_append_of_le_length (by omega), List.append_assoc]

theorem delAt_append_right {u v : List Bool} {idx : Nat} (hge : u.length ≤ idx) :
    delAt (u ++ v) idx = u ++ delAt v (idx - u.length) := by
  unfold delAt
  rw [List.take_append, List.take_of_length_le hge,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.append_assoc]
  have h1 : idx + 1 - u.length = (idx - u.length) + 1 := by omega
  rw [h1]

theorem replicate_append (a b : Nat) (x : Bool) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => simp [List.replicate_succ, ih, Nat.succ_add]

theorem toWordAux_length_mono (m : Position) {n1 n2 : Nat} (h12 : n1 ≤ n2) :
    (toWordAux m n1).length ≤ (toWordAux m n2).length := by
  induction n2 with
  | zero =>
    have h0 : n1 = 0 := by omega
    rw [h0]; exact Nat.le_refl _
  | succ n2 ihn =>
    by_cases h : n1 = n2 + 1
    · rw [h]; exact Nat.le_refl _
    · simp only [toWordAux, List.length_append]
      exact Nat.le_trans (ihn (by omega)) (Nat.le_add_right _ _)

theorem delAt_replicate {r : Nat} {b : Bool} {idx : Nat} (hi : idx < r) :
    delAt (List.replicate r b) idx = List.replicate (r - 1) b := by
  unfold delAt
  rw [List.take_replicate, List.drop_replicate]
  have hmin : min idx r = idx := Nat.min_eq_left (Nat.le_of_lt hi)
  rw [hmin, replicate_append]
  congr 1; omega

theorem trimLeadingTrue_replicate (r : Nat) (w : List Bool) :
    trimLeadingTrue (List.replicate r true ++ w) = trimLeadingTrue w := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ, trimLeadingTrue, ih]

theorem trimLeadingTrue_toWord {m : Position} (hm : ValidPos m) :
    trimLeadingTrue (toWord m) = toWord m := by
  by_cases hnil : m = []
  · subst hnil; rfl
  · rcases toWord_valid hm with h | ⟨_, hhead, _⟩
    · rw [h]; rfl
    · cases hw : toWord m with
      | nil => rfl
      | cons b bs =>
        rw [hw] at hhead
        simp [bit] at hhead
        subst hhead; rfl

theorem maxPart_erase_le (m : Position) (a : Nat) : maxPart (m.erase a) ≤ maxPart m :=
  maxPart_le_of_all (fun _ hx => mem_le_maxPart (List.mem_of_mem_erase hx))

theorem maxPart_erase_eq_of_lt {m : Position} {a : Nat} (hm : ValidPos m) (ha : a ∈ m)
    (hlt : a < maxPart m) : maxPart (m.erase a) = maxPart m := by
  apply Nat.le_antisymm (maxPart_erase_le m a)
  have hne : m ≠ [] := by rintro rfl; cases ha
  have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hne
  have hcnt : 0 < (m.erase a).count (maxPart m) := by
    rw [count_erase_nat]
    simp only [show maxPart m ≠ a by omega, ↓reduceIte]
    exact List.count_pos_iff.mpr hmem
  exact mem_le_maxPart (List.count_pos_iff.mp hcnt)

theorem maxPart_erase_eq_of_count_ge_two {m : Position} {c : Nat} (hcnt : 2 ≤ m.count c)
    (hc : c = maxPart m) : maxPart (m.erase c) = maxPart m := by
  subst hc
  apply Nat.le_antisymm (maxPart_erase_le m (maxPart m))
  have hcnt' : 0 < (m.erase (maxPart m)).count (maxPart m) := by
    rw [count_erase_nat]; simp; omega
  exact mem_le_maxPart (List.count_pos_iff.mp hcnt')

theorem maxPart_removeColumn {m : Position} {j : Nat} (hm : ValidPos m) (hj1 : 1 ≤ j)
    (hjm : j ≤ maxPart m) : maxPart (removeColumn j m) = maxPart m - 1 := by
  have hne : m ≠ [] := by rintro rfl; simp [maxPart] at hjm; omega
  have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hne
  apply Nat.le_antisymm
  · apply maxPart_le_of_all
    intro x hx
    unfold removeColumn at hx
    rw [List.mem_filter, List.mem_map] at hx
    rcases hx.1 with ⟨y, hy, rfl⟩
    have hyle : y ≤ maxPart m := mem_le_maxPart hy
    split <;> omega
  · by_cases h1 : maxPart m = 1
    · omega
    · have hpos : 0 < maxPart m - 1 := by omega
      have hmem' : maxPart m - 1 ∈ removeColumn j m := by
        unfold removeColumn
        rw [List.mem_filter, List.mem_map]
        exact ⟨⟨maxPart m, hmem, by simp [hjm]⟩, decide_eq_true hpos⟩
      exact mem_le_maxPart hmem'

theorem toWord_erase_maxPart {m : Position} (hm : ValidPos m) (hne : m ≠ []) :
    toWord (m.erase (maxPart m)) = delTopRow (toWord m) := by
  have hcpos : 0 < maxPart m := by
    have h0 : maxPart m ≠ 0 := fun h => hne ((maxPart_eq_zero_iff hm).mp h)
    omega
  have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hne
  have hcnt : 0 < m.count (maxPart m) := List.count_pos_iff.mpr hmem
  have hm' : ValidPos (m.erase (maxPart m)) := erase_valid hm (maxPart m)
  have hc'le : maxPart (m.erase (maxPart m)) ≤ maxPart m := maxPart_erase_le m (maxPart m)
  by_cases hge2 : 2 ≤ m.count (maxPart m)
  · have hc'eq : maxPart (m.erase (maxPart m)) = maxPart m :=
      maxPart_erase_eq_of_count_ge_two hge2 rfl
    cases hc : maxPart m with
    | zero => omega
    | succ c0 =>
      have hcnt' : 2 ≤ m.count (c0 + 1) := by rw [← hc]; exact hge2
      have hcongr : toWordAux (m.erase (maxPart m)) c0 = toWordAux m c0 := by
        apply toWordAux_congr
        intro k hk1 hk2
        rw [count_erase_nat]
        simp only [show k ≠ maxPart m by omega, ↓reduceIte]
      have hcm' : (m.erase (maxPart m)).count (maxPart m) = m.count (maxPart m) - 1 := by
        rw [count_erase_nat]; simp
      have hword : toWord m = toWord (m.erase (maxPart m)) ++ [true] := by
        unfold toWord
        rw [hc'eq, hc]
        simp only [toWordAux]
        rw [← hc, hcongr, hcm', hc]
        have hrep : List.replicate (m.count (c0 + 1)) true =
            List.replicate (m.count (c0 + 1) - 1) true ++ [true] := by
          have hr : m.count (c0 + 1) = (m.count (c0 + 1) - 1) + 1 := by omega
          rw [← List.replicate_succ', ← hr]
        rw [hrep]
        simp
      unfold delTopRow
      rw [hword, List.length_append, List.length_singleton]
      have htake : (toWord (m.erase (maxPart m)) ++ [true]).take
          ((toWord (m.erase (maxPart m))).length + 1 - 1) = toWord (m.erase (maxPart m)) := by
        have : (toWord (m.erase (maxPart m))).length + 1 - 1 =
            (toWord (m.erase (maxPart m))).length := by omega
        rw [this, List.take_left]
      rw [htake, trimTrailingFalse_toWord hm', hc]
  · have hcnt1 : m.count (maxPart m) = 1 := by omega
    have hc'lt : maxPart (m.erase (maxPart m)) < maxPart m := by
      by_cases hnil' : m.erase (maxPart m) = []
      · have : maxPart (m.erase (maxPart m)) = 0 := (maxPart_eq_zero_iff hm').mpr hnil'
        omega
      · have hmem' : maxPart (m.erase (maxPart m)) ∈ m.erase (maxPart m) :=
          maxPart_mem_of_ne_nil hm' hnil'
        have hne_c : maxPart (m.erase (maxPart m)) ≠ maxPart m := by
          intro heq
          have hcm'_zero : (m.erase (maxPart m)).count (maxPart m) = 0 := by
            rw [count_erase_nat]; simp [hcnt1]
          have hmem'' : maxPart m ∈ m.erase (maxPart m) :=
            Eq.subst (motive := fun x => x ∈ m.erase (maxPart m)) heq hmem'
          have : 0 < (m.erase (maxPart m)).count (maxPart m) :=
            List.count_pos_iff.mpr hmem''
          omega
        omega
    cases hc : maxPart m with
    | zero => omega
    | succ c0 =>
      have hcongr : toWordAux m (maxPart (m.erase (maxPart m))) =
          toWordAux (m.erase (maxPart m)) (maxPart (m.erase (maxPart m))) := by
        apply toWordAux_congr
        intro k hk1 hk2
        rw [count_erase_nat]
        simp only [show k ≠ maxPart m by omega, ↓reduceIte]
      have hz : ∀ k, maxPart (m.erase (maxPart m)) < k → k ≤ c0 → m.count k = 0 := by
        intro k hk1 hk2
        have hnot : k ∉ m.erase (maxPart m) := fun hmem' => by
          have := mem_le_maxPart hmem'; omega
        have h0 : (m.erase (maxPart m)).count k = 0 := count_eq_zero_of_not_mem hnot
        rw [count_erase_nat] at h0
        simp only [show k ≠ maxPart m by omega, ↓reduceIte] at h0
        exact h0
      have hword : toWord m =
          (toWord (m.erase (maxPart m)) ++
            List.replicate (c0 - maxPart (m.erase (maxPart m)) + 1) false) ++ [true] := by
        unfold toWord
        have hlhs : toWordAux m (maxPart m) =
            toWordAux m c0 ++ (false :: List.replicate (m.count (c0 + 1)) true) := by
          rw [hc]; rfl
        rw [hlhs, toWordAux_zeros_suffix (by omega : maxPart (m.erase (maxPart m)) ≤ c0) hz, hcongr]
        have hmc : m.count (c0 + 1) = 1 := by rw [← hc]; exact hcnt1
        rw [hmc, List.replicate_one, List.replicate_succ']
        simp
      unfold delTopRow
      rw [hword, List.length_append, List.length_singleton]
      have htake : ((toWord (m.erase (maxPart m)) ++
          List.replicate (c0 - maxPart (m.erase (maxPart m)) + 1) false) ++ [true]).take
          ((toWord (m.erase (maxPart m)) ++
            List.replicate (c0 - maxPart (m.erase (maxPart m)) + 1) false).length + 1 - 1) =
          toWord (m.erase (maxPart m)) ++
            List.replicate (c0 - maxPart (m.erase (maxPart m)) + 1) false := by
        have : (toWord (m.erase (maxPart m)) ++
            List.replicate (c0 - maxPart (m.erase (maxPart m)) + 1) false).length + 1 - 1 =
            (toWord (m.erase (maxPart m)) ++
              List.replicate (c0 - maxPart (m.erase (maxPart m)) + 1) false).length := by omega
        rw [this, List.take_left]
      rw [htake, trimTrailingFalse_append_replicate_false, trimTrailingFalse_toWord hm', hc]

theorem toWordAux_erase_split (m : Position) (a c : Nat) (ha1 : 1 ≤ a) (hac : a ≤ c)
    (hcnt : 0 < m.count a) :
    ∃ idx, (toWordAux m (a - 1)).length < idx ∧ idx < (toWordAux m a).length ∧
      delAt (toWordAux m c) idx = toWordAux (m.erase a) c := by
  refine ⟨(toWordAux m (a - 1)).length + 1, by omega, ?_, ?_⟩
  · cases ha : a with
    | zero => omega
    | succ a0 =>
      simp only [toWordAux, Nat.add_sub_cancel, List.length_append, List.length_cons,
        List.length_replicate]
      rw [ha] at hcnt; omega
  · induction c with
    | zero => omega
    | succ c ih =>
      by_cases heq : a = c + 1
      · subst heq
        simp only [toWordAux, Nat.add_sub_cancel]
        have hcongr : toWordAux m c = toWordAux (m.erase (c + 1)) c := by
          apply toWordAux_congr
          intro k hk1 hk2
          rw [count_erase_nat]
          simp only [show k ≠ c + 1 by omega, ↓reduceIte]
        rw [delAt_append_right (by omega : (toWordAux m c).length ≤ (toWordAux m c).length + 1)]
        have hsub : (toWordAux m c).length + 1 - (toWordAux m c).length = 1 := by omega
        rw [hsub]
        have hdel1 : delAt (false :: List.replicate (m.count (c + 1)) true) 1 =
            false :: delAt (List.replicate (m.count (c + 1)) true) 0 := by
          unfold delAt; simp
        rw [hdel1, delAt_replicate hcnt, hcongr]
        have hcnt' : (m.erase (c + 1)).count (c + 1) = m.count (c + 1) - 1 := by
          rw [count_erase_nat]; simp
        rw [hcnt']
      · have hle : a ≤ c := by omega
        have hlt : (toWordAux m (a - 1)).length + 1 < (toWordAux m c).length := by
          have h1 : (toWordAux m (a - 1)).length + 1 < (toWordAux m a).length := by
            cases ha : a with
            | zero => omega
            | succ a0 =>
              simp only [toWordAux, Nat.add_sub_cancel, List.length_append, List.length_cons,
                List.length_replicate]
              rw [ha] at hcnt; omega
          exact Nat.lt_of_lt_of_le h1 (toWordAux_length_mono m hle)
        simp only [toWordAux]
        rw [delAt_append_left hlt, ih hle]
        have hcnt' : (m.erase a).count (c + 1) = m.count (c + 1) := by
          rw [count_erase_nat]
          simp only [show c + 1 ≠ a by omega, ↓reduceIte]
        rw [hcnt']

theorem toWordAux_removeColumn_one (m : Position) (c : Nat) :
    toWordAux m (c + 1) =
      (false :: List.replicate (m.count 1) true) ++ toWordAux (removeColumn 1 m) c := by
  induction c with
  | zero => simp [toWordAux]
  | succ c ih =>
    have hL : toWordAux m (c + 1 + 1) =
        toWordAux m (c + 1) ++ (false :: List.replicate (m.count (c + 2)) true) := rfl
    have hR : toWordAux (removeColumn 1 m) (c + 1) =
        toWordAux (removeColumn 1 m) c ++ (false :: List.replicate ((removeColumn 1 m).count (c + 1)) true) := rfl
    rw [hL, hR, ih, List.append_assoc]
    congr 2
    have hcnt := count_removeColumn 1 m (c + 1) (by omega)
    simp only [show ¬ (c + 1 + 1 < 1) by omega, show ¬ (c + 1 + 1 = 1) by omega, ↓reduceIte] at hcnt
    rw [hcnt]

theorem toWord_removeColumn_one {m : Position} (hm : ValidPos m) (hne : m ≠ []) :
    toWord (removeColumn 1 m) = delLeftCol (toWord m) := by
  have hcpos : 0 < maxPart m := by
    have h0 : maxPart m ≠ 0 := fun h => hne ((maxPart_eq_zero_iff hm).mp h)
    omega
  have hmax : maxPart (removeColumn 1 m) = maxPart m - 1 :=
    maxPart_removeColumn hm (Nat.le_refl 1) hcpos
  unfold delLeftCol
  unfold toWord
  rw [hmax]
  cases hc : maxPart m with
  | zero => omega
  | succ c0 =>
    rw [toWordAux_removeColumn_one]
    simp only [Nat.add_sub_cancel, List.cons_append, List.drop_succ_cons, List.drop_zero]
    rw [trimLeadingTrue_replicate]
    have hval := removeColumn_valid 1 m
    have htr := trimLeadingTrue_toWord hval
    unfold toWord at htr
    rw [hmax, hc] at htr
    simpa using htr.symm

theorem toWordAux_removeColumn_ge_two (m : Position) (j c : Nat) (hj : 2 ≤ j) (hjc : j ≤ c) :
    delAt (toWordAux m c) (toWordAux m (j - 1)).length =
      toWordAux (removeColumn j m) (c - 1) := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases heq : j = c + 1
    · subst heq
      simp only [Nat.add_sub_cancel]
      cases hc : c with
      | zero => omega
      | succ c0 =>
        have hcongr : toWordAux m c0 = toWordAux (removeColumn (c0 + 2) m) c0 := by
          apply toWordAux_congr
          intro k hk1 hk2
          rw [count_removeColumn (c0 + 2) m k hk1]
          simp only [show k + 1 < c0 + 2 by omega, ↓reduceIte]
        simp only [toWordAux]
        rw [delAt_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self]
        have hdel0 : delAt (false :: List.replicate (m.count (c0 + 2)) true) 0 =
            List.replicate (m.count (c0 + 2)) true := by
          unfold delAt; simp
        rw [hdel0, hcongr, List.append_assoc]
        congr 1
        simp only [List.cons_append, replicate_append]
        have hcnt := count_removeColumn (c0 + 2) m (c0 + 1) (by omega)
        simp only [show ¬ (c0 + 1 + 1 < c0 + 2) by omega, ↓reduceIte] at hcnt
        rw [← hcnt]
    · have hle : j ≤ c := by omega
      have hlt : (toWordAux m (j - 1)).length < (toWordAux m c).length := by
        have h1 : (toWordAux m (j - 1)).length < (toWordAux m j).length := by
          cases hj' : j with
          | zero => omega
          | succ j0 =>
            simp only [toWordAux, Nat.add_sub_cancel, List.length_append, List.length_cons]
            omega
        exact Nat.lt_of_lt_of_le h1 (toWordAux_length_mono m hle)
      simp only [toWordAux]
      rw [delAt_append_left hlt, ih hle]
      cases hc : c with
      | zero => omega
      | succ c0 =>
        simp only [Nat.add_sub_cancel, toWordAux]
        have hcnt := count_removeColumn j m (c0 + 1) (by omega)
        simp only [show ¬ (c0 + 1 + 1 < j) by omega, show ¬ (c0 + 1 + 1 = j) by omega,
          ↓reduceIte] at hcnt
        rw [hcnt]

theorem isMove_to_wordMove {m n : Position} (hm : ValidPos m) (hmove : IsMove m n) :
    WordMove (toWord m) (toWord n) := by
  have hne : m ≠ [] := by
    rintro rfl
    rcases hmove with ⟨a, ha, _⟩ | ⟨j, hj1, hjm, _⟩
    · cases ha
    · simp [maxPart] at hjm; omega
  have hwne : toWord m ≠ [] := fun h => hne ((toWord_nil_iff hm).mp h)
  refine ⟨hwne, ?_⟩
  rcases hmove with ⟨a, ha, rfl⟩ | ⟨j, hj1, hjm, rfl⟩
  · have hale : a ≤ maxPart m := mem_le_maxPart ha
    by_cases heq : a = maxPart m
    · subst heq; left; exact toWord_erase_maxPart hm hne
    · have hlt : a < maxPart m := by omega
      right; right
      have hcnt : 0 < m.count a := List.count_pos_iff.mpr ha
      rcases toWordAux_erase_split m a (maxPart m) (hm a ha) hale hcnt with
        ⟨idx, hlo, hhi, hdel⟩
      refine ⟨idx, by omega, ?_, ?_⟩
      · have hstrict : (toWordAux m a).length < (toWordAux m (maxPart m)).length := by
          have h1 : (toWordAux m a).length < (toWordAux m (a + 1)).length := by
            simp only [toWordAux, List.length_append, List.length_cons]; omega
          exact Nat.lt_of_lt_of_le h1 (toWordAux_length_mono m (by omega))
        unfold toWord; omega
      · unfold toWord
        rw [maxPart_erase_eq_of_lt hm ha hlt, hdel]
  · by_cases hj : j = 1
    · subst hj; right; left; exact toWord_removeColumn_one hm hne
    · right; right
      refine ⟨(toWordAux m (j - 1)).length, ?_, ?_, ?_⟩
      · rw [toWordAux_length]; omega
      · have hmem : maxPart m ∈ m := maxPart_mem_of_ne_nil hm hne
        have hcnt : 0 < m.count (maxPart m) := List.count_pos_iff.mpr hmem
        have hle_j : (toWordAux m (j - 1)).length + 1 < (toWordAux m (maxPart m)).length := by
          cases hc : maxPart m with
          | zero => omega
          | succ c0 =>
            rw [hc] at hcnt hjm
            have h1 := toWordAux_length_mono m (by omega : j - 1 ≤ c0)
            simp only [toWordAux, List.length_append, List.length_cons, List.length_replicate]
            omega
        unfold toWord; exact hle_j
      · unfold toWord
        rw [maxPart_removeColumn hm hj1 hjm]
        exact (toWordAux_removeColumn_ge_two m j (maxPart m) (by omega) hjm).symm

theorem toWordAux_delAt_classify (m : Position) (c idx : Nat) (h0 : 0 < idx)
    (hlt : idx < (toWordAux m c).length) :
    (∃ j, 2 ≤ j ∧ j ≤ c ∧ idx = (toWordAux m (j - 1)).length) ∨
    (∃ a, 1 ≤ a ∧ a ≤ c ∧ 0 < m.count a ∧
      (a = c → idx + 1 < (toWordAux m c).length → 2 ≤ m.count c) ∧
      delAt (toWordAux m c) idx = toWordAux (m.erase a) c) := by
  induction c with
  | zero => simp [toWordAux] at hlt
  | succ c ih =>
    simp only [toWordAux, List.length_append, List.length_cons, List.length_replicate] at hlt
    by_cases hleft : idx < (toWordAux m c).length
    · rcases ih hleft with ⟨j, hj2, hjc, hidx⟩ | ⟨a, ha1, hac, hcnt, _, hdel⟩
      · left; exact ⟨j, hj2, by omega, hidx⟩
      · right
        refine ⟨a, ha1, by omega, hcnt, fun heq _ => by omega, ?_⟩
        simp only [toWordAux]
        rw [delAt_append_left hleft, hdel]
        have hcnt' : (m.erase a).count (c + 1) = m.count (c + 1) := by
          rw [count_erase_nat]
          simp only [show c + 1 ≠ a by omega, ↓reduceIte]
        rw [hcnt']
    · by_cases heq : idx = (toWordAux m c).length
      · have hcpos : 0 < c := by
          cases c with
          | zero => simp [toWordAux] at heq; omega
          | succ _ => omega
        left; exact ⟨c + 1, by omega, Nat.le_refl _, heq⟩
      · right
        have hgt : (toWordAux m c).length < idx := by omega
        have hcnt : 0 < m.count (c + 1) := by omega
        refine ⟨c + 1, by omega, Nat.le_refl _, hcnt, ?_, ?_⟩
        · intro _ hstrict
          simp only [toWordAux, List.length_append, List.length_cons,
            List.length_replicate] at hstrict
          omega
        · simp only [toWordAux]
          rw [delAt_append_right (by omega : (toWordAux m c).length ≤ idx)]
          have hsub : idx - (toWordAux m c).length = (idx - (toWordAux m c).length - 1) + 1 := by omega
          rw [hsub]
          have hdel_cons : delAt (false :: List.replicate (m.count (c + 1)) true)
              ((idx - (toWordAux m c).length - 1) + 1) =
              false :: delAt (List.replicate (m.count (c + 1)) true)
                (idx - (toWordAux m c).length - 1) := by
            unfold delAt; simp
          rw [hdel_cons, delAt_replicate (by omega)]
          have hcongr : toWordAux m c = toWordAux (m.erase (c + 1)) c := by
            apply toWordAux_congr
            intro k hk1 hk2
            rw [count_erase_nat]
            simp only [show k ≠ c + 1 by omega, ↓reduceIte]
          have hcnt' : (m.erase (c + 1)).count (c + 1) = m.count (c + 1) - 1 := by
            rw [count_erase_nat]; simp
          rw [hcongr, hcnt']

theorem wordMove_to_isMove {m : Position} {w' : List Bool} (hm : ValidPos m)
    (hwm : WordMove (toWord m) w') : ∃ n, IsMove m n ∧ toWord n = w' := by
  rcases hwm with ⟨hwne, htop | hleft | ⟨idx, h0, hlt, rfl⟩⟩
  · have hne : m ≠ [] := fun h => hwne ((toWord_nil_iff hm).mpr h)
    refine ⟨m.erase (maxPart m), Or.inl ⟨maxPart m, maxPart_mem_of_ne_nil hm hne, rfl⟩, ?_⟩
    rw [htop]; exact toWord_erase_maxPart hm hne
  · have hne : m ≠ [] := fun h => hwne ((toWord_nil_iff hm).mpr h)
    have hcpos : 0 < maxPart m := by
      have h0 : maxPart m ≠ 0 := fun h => hne ((maxPart_eq_zero_iff hm).mp h)
      omega
    refine ⟨removeColumn 1 m, Or.inr ⟨1, Nat.le_refl 1, hcpos, rfl⟩, ?_⟩
    rw [hleft]; exact toWord_removeColumn_one hm hne
  · unfold toWord at hlt ⊢
    rcases toWordAux_delAt_classify m (maxPart m) idx h0 (by omega) with
      ⟨j, hj2, hjm, rfl⟩ | ⟨a, ha1, ham, hcnt, hge2, hdel⟩
    · refine ⟨removeColumn j m, Or.inr ⟨j, by omega, hjm, rfl⟩, ?_⟩
      rw [maxPart_removeColumn hm (by omega) hjm]
      exact (toWordAux_removeColumn_ge_two m j (maxPart m) hj2 hjm).symm
    · have ha : a ∈ m := List.count_pos_iff.mp hcnt
      refine ⟨m.erase a, Or.inl ⟨a, ha, rfl⟩, ?_⟩
      by_cases heq : a = maxPart m
      · rw [maxPart_erase_eq_of_count_ge_two (heq ▸ hge2 heq hlt) heq, hdel]
      · rw [maxPart_erase_eq_of_lt hm ha (by omega), hdel]

/-! ## Part 3: Closed-Form Predicate `IsPStar` & Young-Diagram Conjugation Symmetry -/

/-- Count `i < n` with `P i = true`. -/
def countLt (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countLt P n + if P n then 1 else 0

/-- Count `i ∈ [lo, hi)` with `P i = true`. -/
def countRange (P : Nat → Bool) (lo hi : Nat) : Nat :=
  countLt (fun i => decide (lo ≤ i) && P i) hi

/-- Smallest `i < L` with `P i = true`, or `L` if none. -/
def firstMatchAux (P : Nat → Bool) (L : Nat) : Nat → Nat
  | 0 => L
  | k + 1 =>
    let i := L - (k + 1)
    if P i then i else firstMatchAux P L k

def firstMatch (P : Nat → Bool) (L : Nat) : Nat := firstMatchAux P L L

/-- `1 +` largest `i < L` with `P i = true`, or `0` if none. -/
def lastMatch1 (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if P n then n + 1 else lastMatch1 P n

/-- `q*(w) = min ({ odd i < L | w[i] = 0 } ∪ {L})`. -/
def qStar (w : List Bool) : Nat :=
  firstMatch (fun i => decide (i % 2 = 1) && !(bit w i)) w.length

/-- `p*(w) + 1`: `0` if no even `i < L` has `w[i] = 1`, else `p*(w) + 1`. -/
def pStar1 (w : List Bool) : Nat :=
  lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length

/-- `zL(w) = #{ even i < min(p*, q*) | w[i] = 0 }`. -/
def zL (w : List Bool) : Nat :=
  countRange (fun i => decide (i % 2 = 0) && !(bit w i)) 0 (min (pStar1 w - 1) (qStar w))

/-- `oR(w) = #{ odd i ∈ (max(p*, q*), L) | w[i] = 1 }`. -/
def oR (w : List Bool) : Nat :=
  countRange (fun i => decide (i % 2 = 1) && bit w i) (max (pStar1 w) (qStar w + 1)) w.length

/-- `k(w) = #{ even i < L - 1 | p* < i ∧ i + 1 < q* } = ⌊q*/2⌋ - ⌊(p*+2)/2⌋`. -/
def kVal (w : List Bool) : Nat :=
  qStar w / 2 - (pStar1 w + 1) / 2

/-- Parity invariant `Φ(w) = (zL + oR + k) % 2`. -/
def phi (w : List Bool) : Nat :=
  (zL w + oR w + kVal w) % 2

/-- Exact closed-form predicate for CRIM `P`-positions on boundary words. -/
def IsPStar (w : List Bool) : Prop :=
  w = [] ∨ (w.length % 2 = 0 ∧ phi w = 0)

/-- Young-diagram conjugation on binary boundary words: reverse and flip all bits. -/
def conjWord (w : List Bool) : List Bool :=
  (w.reverse).map (! ·)

/-! ### Core lemmas for `countLt`, `countRange`, `firstMatch`, `lastMatch1` -/

theorem countLt_congr {P Q : Nat → Bool} {n : Nat} (h : ∀ i < n, P i = Q i) :
    countLt P n = countLt Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countLt, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem countLt_zero_of_false {P : Nat → Bool} {n : Nat} (h : ∀ i < n, P i = false) :
    countLt P n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countLt, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

theorem countRange_congr {P Q : Nat → Bool} {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → P i = Q i) :
    countRange P lo hi = countRange Q lo hi := by
  unfold countRange
  apply countLt_congr
  intro i hi'
  by_cases hlo : lo ≤ i
  · simp [hlo, h i hlo hi']
  · simp [hlo]

theorem countRange_empty {P : Nat → Bool} {lo hi : Nat} (h : hi ≤ lo) :
    countRange P lo hi = 0 := by
  unfold countRange
  apply countLt_zero_of_false
  intro i hi'
  have : ¬ (lo ≤ i) := by omega
  simp [this]

theorem countRange_zero_of_false {P : Nat → Bool} {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → P i = false) :
    countRange P lo hi = 0 := by
  unfold countRange
  apply countLt_zero_of_false
  intro i hi'
  by_cases hlo : lo ≤ i
  · simp [hlo, h i hlo hi']
  · simp [hlo]

theorem countRange_succ_right {P : Nat → Bool} {lo hi : Nat} (h : lo ≤ hi) :
    countRange P lo (hi + 1) = countRange P lo hi + if P hi then 1 else 0 := by
  unfold countRange
  simp only [countLt, decide_eq_true h, Bool.true_and]

theorem countRange_split {P : Nat → Bool} {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    countRange P lo hi = countRange P lo mid + countRange P mid hi := by
  induction hi with
  | zero =>
    have hm : mid = 0 := by omega
    have hl : lo = 0 := by omega
    subst hm; subst hl; rfl
  | succ hi ih =>
    by_cases heq : mid = hi + 1
    · subst heq; simp [countRange_empty (Nat.le_refl _)]
    · have h2' : mid ≤ hi := by omega
      rw [countRange_succ_right (by omega), countRange_succ_right h2', ih h2']
      omega

theorem countRange_succ_left {P : Nat → Bool} {lo hi : Nat} (h : lo < hi) :
    countRange P lo hi = (if P lo then 1 else 0) + countRange P (lo + 1) hi := by
  rw [countRange_split (by omega : lo ≤ lo + 1) (by omega : lo + 1 ≤ hi)]
  have h1 : countRange P lo (lo + 1) = if P lo then 1 else 0 := by
    rw [countRange_succ_right (Nat.le_refl lo), countRange_empty (Nat.le_refl lo), Nat.zero_add]
  rw [h1]

theorem countRange_one_point {P : Nat → Bool} {lo hi j : Nat}
    (hlo : lo ≤ j) (hhi : j < hi) (hj : P j = true)
    (hother : ∀ i, lo ≤ i → i < hi → i ≠ j → P i = false) :
    countRange P lo hi = 1 := by
  rw [countRange_split hlo (by omega : j ≤ hi),
      countRange_succ_left hhi,
      countRange_zero_of_false (fun i h1 h2 => hother i h1 (by omega) (by omega)),
      countRange_zero_of_false (fun i h1 h2 => hother i (by omega) h2 (by omega)),
      hj]
  rfl

theorem countRange_point_flip {P Q : Nat → Bool} {lo hi j : Nat}
    (hlo : lo ≤ j) (hhi : j < hi) (hP : P j = true) (hQ : Q j = false)
    (hother : ∀ i, lo ≤ i → i < hi → i ≠ j → P i = Q i) :
    countRange P lo hi = countRange Q lo hi + 1 := by
  rw [countRange_split hlo (by omega : j ≤ hi),
      countRange_succ_left hhi,
      countRange_split (P := Q) hlo (by omega : j ≤ hi),
      countRange_succ_left (P := Q) hhi,
      hP, hQ]
  have hL : countRange P lo j = countRange Q lo j :=
    countRange_congr (fun i h1 h2 => hother i h1 (by omega) (by omega))
  have hR : countRange P (j + 1) hi = countRange Q (j + 1) hi :=
    countRange_congr (fun i h1 h2 => hother i (by omega) h2 (by omega))
  rw [hL, hR]; simp; omega

theorem countRange_shift (P : Nat → Bool) (lo hi d : Nat) :
    countRange (fun i => P (i + d)) lo hi = countRange P (lo + d) (hi + d) := by
  by_cases h : hi ≤ lo
  · rw [countRange_empty h, countRange_empty (by omega)]
  · induction hi with
    | zero => omega
    | succ hi ih =>
      by_cases h' : hi ≤ lo
      · have heq : hi = lo := by omega
        rw [heq]
        rw [countRange_succ_right (Nat.le_refl _), countRange_empty (Nat.le_refl _)]
        have hs : lo + 1 + d = (lo + d) + 1 := by omega
        rw [hs, countRange_succ_right (Nat.le_refl _), countRange_empty (Nat.le_refl _)]
      · have hs : hi + 1 + d = (hi + d) + 1 := by omega
        rw [countRange_succ_right (by omega), hs, countRange_succ_right (by omega), ih h']

theorem countRange_reverse (P : Nat → Bool) (L lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi ≤ L) :
    countRange (fun i => P (L - 1 - i)) lo hi = countRange P (L - hi) (L - lo) := by
  induction hi with
  | zero =>
    have h0 : lo = 0 := by omega
    subst h0
    rw [countRange_empty (Nat.le_refl _), countRange_empty (Nat.le_refl _)]
  | succ hi ih =>
    by_cases heq : lo = hi + 1
    · subst heq
      rw [countRange_empty (Nat.le_refl _), countRange_empty (Nat.le_refl _)]
    · have h1' : lo ≤ hi := by omega
      rw [countRange_succ_right h1', ih h1' (by omega)]
      have hlt : L - (hi + 1) < L - lo := by omega
      rw [countRange_succ_left hlt]
      have hs1 : L - (hi + 1) = L - 1 - hi := by omega
      have hs2 : L - (hi + 1) + 1 = L - hi := by omega
      rw [hs2, hs1]; omega

theorem countRange_even_all (lo hi : Nat) (h1 : lo ≤ hi) (hlo : lo % 2 = 0) (hhi : hi % 2 = 0) :
    countRange (fun i => decide (i % 2 = 0)) lo hi = (hi - lo) / 2 := by
  suffices ∀ d, countRange (fun i => decide (i % 2 = 0)) lo (lo + 2 * d) = d by
    have hd : hi = lo + 2 * ((hi - lo) / 2) := by omega
    rw [hd, this ((hi - lo) / 2)]; omega
  intro d
  induction d with
  | zero => simp [countRange_empty (Nat.le_refl _)]
  | succ d ih =>
    have h1' : lo + 2 * (d + 1) = (lo + 2 * d + 1) + 1 := by omega
    rw [h1', countRange_succ_right (by omega), countRange_succ_right (by omega), ih]
    have he1 : (lo + 2 * d) % 2 = 0 := by omega
    have he2 : ¬ ((lo + 2 * d + 1) % 2 = 0) := by omega
    simp [he1, he2]

/-! ### Characterization of `firstMatch` and `lastMatch1` -/

theorem firstMatchAux_spec (P : Nat → Bool) (L k : Nat) (hk : k ≤ L) :
    (firstMatchAux P L k = L ∧ ∀ j, L - k ≤ j → j < L → P j = false) ∨
    (L - k ≤ firstMatchAux P L k ∧ firstMatchAux P L k < L ∧
      P (firstMatchAux P L k) = true ∧ ∀ j, L - k ≤ j → j < firstMatchAux P L k → P j = false) := by
  induction k with
  | zero => left; exact ⟨rfl, fun j h1 h2 => by omega⟩
  | succ k ih =>
    simp only [firstMatchAux]
    by_cases hp : P (L - (k + 1)) = true
    · right
      simp only [hp, ↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, trivial, fun j h1 h2 => by omega⟩
    · have hpf : P (L - (k + 1)) = false := by cases h : P (L - (k + 1)) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      rcases ih (by omega) with ⟨heq, hall⟩ | ⟨hlo, hhi, htr, hmin⟩
      · left
        refine ⟨heq, fun j h1 h2 => ?_⟩
        by_cases hj : j = L - (k + 1)
        · rw [hj]; exact hpf
        · exact hall j (by omega) h2
      · right
        refine ⟨by omega, hhi, htr, fun j h1 h2 => ?_⟩
        by_cases hj : j = L - (k + 1)
        · rw [hj]; exact hpf
        · exact hmin j (by omega) h2

theorem firstMatch_spec (P : Nat → Bool) (L : Nat) :
    (firstMatch P L = L ∧ ∀ j < L, P j = false) ∨
    (firstMatch P L < L ∧ P (firstMatch P L) = true ∧ ∀ j < firstMatch P L, P j = false) := by
  unfold firstMatch
  rcases firstMatchAux_spec P L L (Nat.le_refl L) with ⟨heq, hall⟩ | ⟨_, hhi, htr, hmin⟩
  · left; exact ⟨heq, fun j hj => hall j (by omega) hj⟩
  · right; exact ⟨hhi, htr, fun j hj => hmin j (by omega) hj⟩

theorem firstMatch_le (P : Nat → Bool) (L : Nat) : firstMatch P L ≤ L := by
  rcases firstMatch_spec P L with ⟨h, _⟩ | ⟨h, _, _⟩ <;> omega

theorem firstMatch_eq_of_none {P : Nat → Bool} {L : Nat} (h : ∀ j < L, P j = false) :
    firstMatch P L = L := by
  rcases firstMatch_spec P L with ⟨heq, _⟩ | ⟨hlt, htr, _⟩
  · exact heq
  · rw [h _ hlt] at htr; cases htr

theorem firstMatch_eq_of_some {P : Nat → Bool} {L q : Nat} (hq : q < L) (htr : P q = true)
    (hmin : ∀ j < q, P j = false) : firstMatch P L = q := by
  rcases firstMatch_spec P L with ⟨_, hall⟩ | ⟨hlt, htr', hmin'⟩
  · rw [hall q hq] at htr; cases htr
  · by_cases hlt1 : firstMatch P L < q
    · rw [hmin _ hlt1] at htr'; cases htr'
    · by_cases hlt2 : q < firstMatch P L
      · rw [hmin' q hlt2] at htr; cases htr
      · omega

theorem lastMatch1_spec (P : Nat → Bool) (L : Nat) :
    (lastMatch1 P L = 0 ∧ ∀ j < L, P j = false) ∨
    (0 < lastMatch1 P L ∧ lastMatch1 P L ≤ L ∧ P (lastMatch1 P L - 1) = true ∧
      ∀ j, lastMatch1 P L ≤ j → j < L → P j = false) := by
  induction L with
  | zero => left; exact ⟨rfl, fun j hj => by omega⟩
  | succ L ih =>
    simp only [lastMatch1]
    by_cases hp : P L = true
    · right
      simp only [hp, ↓reduceIte]
      exact ⟨by omega, Nat.le_refl _, by simpa using hp, fun j h1 h2 => by omega⟩
    · have hpf : P L = false := by cases h : P L <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      rcases ih with ⟨h0, hall⟩ | ⟨hpos, hle, htr, hmax⟩
      · left
        refine ⟨h0, fun j hj => ?_⟩
        by_cases heq : j = L
        · rw [heq]; exact hpf
        · exact hall j (by omega)
      · right
        refine ⟨hpos, by omega, htr, fun j h1 h2 => ?_⟩
        by_cases heq : j = L
        · rw [heq]; exact hpf
        · exact hmax j h1 (by omega)

theorem lastMatch1_le (P : Nat → Bool) (L : Nat) : lastMatch1 P L ≤ L := by
  rcases lastMatch1_spec P L with ⟨h, _⟩ | ⟨_, h, _, _⟩ <;> omega

theorem lastMatch1_eq_zero {P : Nat → Bool} {L : Nat} (h : ∀ j < L, P j = false) :
    lastMatch1 P L = 0 := by
  rcases lastMatch1_spec P L with ⟨h0, _⟩ | ⟨hpos, hle, htr, _⟩
  · exact h0
  · rw [h _ (by omega)] at htr; cases htr

theorem lastMatch1_eq_some {P : Nat → Bool} {L p : Nat} (hp : p < L) (htr : P p = true)
    (hmax : ∀ j, p < j → j < L → P j = false) : lastMatch1 P L = p + 1 := by
  rcases lastMatch1_spec P L with ⟨_, hall⟩ | ⟨hpos, hle, htr', hmax'⟩
  · rw [hall p hp] at htr; cases htr
  · by_cases h1 : lastMatch1 P L - 1 < p
    · rw [hmax' p (by omega) hp] at htr; cases htr
    · by_cases h2 : p < lastMatch1 P L - 1
      · rw [hmax (lastMatch1 P L - 1) h2 (by omega)] at htr'; cases htr'
      · omega

theorem firstMatch_reverse (P : Nat → Bool) (L : Nat) :
    firstMatch (fun i => P (L - 1 - i)) L = L - lastMatch1 P L := by
  rcases lastMatch1_spec P L with ⟨h0, hall⟩ | ⟨hpos, hle, htr, hmax⟩
  · rw [h0, Nat.sub_zero]
    exact firstMatch_eq_of_none (fun j hj => hall (L - 1 - j) (by omega))
  · apply firstMatch_eq_of_some (by omega)
    · have : L - 1 - (L - lastMatch1 P L) = lastMatch1 P L - 1 := by omega
      rw [this]; exact htr
    · intro j hj
      exact hmax (L - 1 - j) (by omega) (by omega)

theorem lastMatch1_reverse (P : Nat → Bool) (L : Nat) :
    lastMatch1 (fun i => P (L - 1 - i)) L = L - firstMatch P L := by
  rcases firstMatch_spec P L with ⟨heq, hall⟩ | ⟨hlt, htr, hmin⟩
  · rw [heq, Nat.sub_self]
    exact lastMatch1_eq_zero (fun j hj => hall (L - 1 - j) (by omega))
  · have hsub : L - firstMatch P L = (L - 1 - firstMatch P L) + 1 := by omega
    rw [hsub]
    apply lastMatch1_eq_some (by omega)
    · have : L - 1 - (L - 1 - firstMatch P L) = firstMatch P L := by omega
      rw [this]; exact htr
    · intro j h1 h2
      exact hmin (L - 1 - j) (by omega)

/-! ### Mirror Symmetry (`conjWord`) -/

theorem conjWord_length (w : List Bool) : (conjWord w).length = w.length := by
  simp [conjWord]

theorem conjWord_invol (w : List Bool) : conjWord (conjWord w) = w := by
  unfold conjWord
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have hfn : ((! ·) ∘ (! ·)) = id := by funext b; cases b <;> rfl
  rw [hfn, List.map_id]

theorem bit_conjWord {w : List Bool} {i : Nat} (hi : i < w.length) :
    bit (conjWord w) i = !(bit w (w.length - 1 - i)) := by
  rw [bit_getD_lt (by rw [conjWord_length]; exact hi),
      bit_getD_lt (by omega)]
  unfold conjWord
  rw [List.getElem_map, List.getElem_reverse]

theorem conjWord_valid {w : List Bool} (hv : ValidWord w) : ValidWord (conjWord w) := by
  rcases hv with rfl | ⟨hlen, h0, h1⟩
  · left; rfl
  · right
    rw [conjWord_length]
    refine ⟨hlen, ?_, ?_⟩
    · rw [bit_conjWord (by omega), Nat.sub_zero, h1]; rfl
    · rw [bit_conjWord (by omega), Nat.sub_self, h0]; rfl

theorem qStar_conjWord {w : List Bool} (heven : w.length % 2 = 0) :
    qStar (conjWord w) = w.length - pStar1 w := by
  unfold qStar pStar1
  rw [conjWord_length]
  let P' : Nat → Bool := fun i => decide ((w.length - 1 - i) % 2 = 0) && bit w (w.length - 1 - i)
  have heq : firstMatch (fun i => decide (i % 2 = 1) && !bit (conjWord w) i) w.length =
      firstMatch P' w.length := by
    rcases firstMatch_spec P' w.length with ⟨hL, hall⟩ | ⟨hlt, htr, hmin⟩
    · rw [hL]
      apply firstMatch_eq_of_none
      intro j hj
      rw [bit_conjWord hj, Bool.not_not]
      have hpar : (j % 2 = 1) ↔ ((w.length - 1 - j) % 2 = 0) := by omega
      have h := hall j hj
      simp only [P'] at h
      by_cases hp : j % 2 = 1
      · simp [hp, hpar.mp hp] at h ⊢; exact h
      · simp [hp]
    · rw [firstMatch_eq_of_some hlt]
      · rw [bit_conjWord hlt, Bool.not_not]
        simp only [P'] at htr
        have hpar : (firstMatch P' w.length % 2 = 1) ↔ ((w.length - 1 - firstMatch P' w.length) % 2 = 0) := by omega
        rw [Bool.and_eq_true, decide_eq_true_eq] at htr
        by_cases hp : firstMatch P' w.length % 2 = 1
        · simp only [hp, decide_true, Bool.true_and]
          exact htr.2
        · have hn : ¬ ((w.length - 1 - firstMatch P' w.length) % 2 = 0) := fun h => hp (hpar.mpr h)
          exact absurd htr.1 hn
      · intro j hj
        rw [bit_conjWord (by omega), Bool.not_not]
        have hpar : (j % 2 = 1) ↔ ((w.length - 1 - j) % 2 = 0) := by omega
        have h := hmin j hj
        simp only [P'] at h
        by_cases hp : j % 2 = 1
        · simp [hp, hpar.mp hp] at h ⊢; exact h
        · simp [hp]
  rw [heq]
  exact firstMatch_reverse (fun i => decide (i % 2 = 0) && bit w i) w.length

theorem pStar1_conjWord {w : List Bool} (heven : w.length % 2 = 0) :
    pStar1 (conjWord w) = w.length - qStar w := by
  have h := qStar_conjWord (w := conjWord w) (by rw [conjWord_length]; exact heven)
  rw [conjWord_invol, conjWord_length] at h
  have hle : pStar1 (conjWord w) ≤ w.length := by
    unfold pStar1; rw [conjWord_length]; exact lastMatch1_le _ _
  omega

theorem zL_conjWord {w : List Bool} (heven : w.length % 2 = 0) :
    zL (conjWord w) = oR w := by
  unfold zL oR
  rw [pStar1_conjWord heven, qStar_conjWord heven]
  have hqle : qStar w ≤ w.length := firstMatch_le _ _
  have hple : pStar1 w ≤ w.length := lastMatch1_le _ _
  have hhi_le : min (w.length - qStar w - 1) (w.length - pStar1 w) ≤ w.length := by omega
  have hcongr : countRange (fun i => decide (i % 2 = 0) && !bit (conjWord w) i) 0
      (min (w.length - qStar w - 1) (w.length - pStar1 w)) =
      countRange (fun i => decide ((w.length - 1 - i) % 2 = 1) && bit w (w.length - 1 - i)) 0
      (min (w.length - qStar w - 1) (w.length - pStar1 w)) := by
    apply countRange_congr
    intro i _ hi
    rw [bit_conjWord (by omega), Bool.not_not]
    have hpar : (i % 2 = 0) ↔ ((w.length - 1 - i) % 2 = 1) := by omega
    by_cases hp : i % 2 = 0
    · simp [hp, hpar.mp hp]
    · have hn : ¬ ((w.length - 1 - i) % 2 = 1) := fun h => hp (hpar.mpr h)
      simp [hp, hn]
  rw [hcongr, countRange_reverse (fun j => decide (j % 2 = 1) && bit w j) w.length 0 _ (Nat.zero_le _) hhi_le, Nat.sub_zero]
  by_cases hqL : qStar w = w.length
  · rw [hqL]
    have h1 : w.length - min (w.length - w.length - 1) (w.length - pStar1 w) = w.length := by omega
    rw [h1, countRange_empty (Nat.le_refl _), countRange_empty (by omega)]
  · have heq : w.length - min (w.length - qStar w - 1) (w.length - pStar1 w) =
        max (pStar1 w) (qStar w + 1) := by omega
    rw [heq]

theorem oR_conjWord {w : List Bool} (heven : w.length % 2 = 0) :
    oR (conjWord w) = zL w := by
  have h := zL_conjWord (w := conjWord w) (by rw [conjWord_length]; exact heven)
  rw [conjWord_invol] at h
  exact h.symm

theorem kVal_conjWord {w : List Bool} (heven : w.length % 2 = 0) :
    kVal (conjWord w) = kVal w := by
  unfold kVal
  rw [qStar_conjWord heven, pStar1_conjWord heven]
  have hqle : qStar w ≤ w.length := firstMatch_le _ _
  have hple : pStar1 w ≤ w.length := lastMatch1_le _ _
  omega

theorem phi_conjWord {w : List Bool} (heven : w.length % 2 = 0) :
    phi (conjWord w) = phi w := by
  unfold phi
  rw [zL_conjWord heven, oR_conjWord heven, kVal_conjWord heven]
  omega

theorem isPStar_conjWord {w : List Bool} :
    IsPStar (conjWord w) ↔ IsPStar w := by
  unfold IsPStar
  rw [conjWord_length]
  constructor
  · rintro (hnil | ⟨heven, hphi⟩)
    · left
      have hlen : (conjWord w).length = 0 := by rw [hnil]; rfl
      rw [conjWord_length] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    · right; rw [phi_conjWord heven] at hphi; exact ⟨heven, hphi⟩
  · rintro (rfl | ⟨heven, hphi⟩)
    · left; rfl
    · right; rw [phi_conjWord heven]; exact ⟨heven, hphi⟩

theorem conjWord_delLeftCol (w : List Bool) :
    conjWord (delLeftCol w) = delTopRow (conjWord w) := by
  unfold delLeftCol delTopRow trimTrailingFalse conjWord
  rw [List.length_map, List.length_reverse]
  have h1 : (List.map (! ·) w.reverse).take (w.length - 1) =
      (w.drop 1).reverse.map (! ·) := by
    cases w with
    | nil => rfl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.reverse_cons, List.map_append,
        List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero]
      have hlen : (xs.reverse.map (! ·)).length = xs.length := by simp
      rw [← hlen, List.take_left]
  rw [h1, ← List.map_reverse, List.reverse_reverse]
  suffices ∀ u : List Bool, (trimLeadingTrue u).reverse.map (! ·) =
      ((u.map (! ·)).dropWhile (· == false)).reverse by
    exact this (w.drop 1)
  intro u
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [trimLeadingTrue, ih]

theorem conjWord_delTopRow (w : List Bool) :
    conjWord (delTopRow w) = delLeftCol (conjWord w) := by
  have h := conjWord_delLeftCol (conjWord w)
  rw [conjWord_invol] at h
  have := congrArg conjWord h
  rw [conjWord_invol] at this
  exact this.symm

theorem conjWord_delAt {w : List Bool} {idx : Nat} (hi : idx < w.length) :
    conjWord (delAt w idx) = delAt (conjWord w) (w.length - 1 - idx) := by
  apply List.ext_getElem
  · simp [conjWord, delAt]; omega
  · intro i h1 h2
    have hlen1 : (delAt w idx).length = w.length - 1 := by
      unfold delAt; simp; omega
    have hlen2 : (delAt (conjWord w) (w.length - 1 - idx)).length = w.length - 1 := by
      unfold delAt; simp [conjWord]; omega
    have hi' : i < w.length - 1 := by rw [conjWord_length, hlen1] at h1; exact h1
    have hbit : ∀ u k, k < u.length → (delAt u k).length = u.length - 1 := by
      intro u k hk; unfold delAt; simp; omega
    have hget_delAt : ∀ (u : List Bool) (k j : Nat) (hk : k < u.length)
        (hj : j < (delAt u k).length),
        (delAt u k)[j] = if j < k then u[j]'(by have := hbit u k hk; omega)
                         else u[j + 1]'(by have := hbit u k hk; omega) := by
      intro u k j hk hj
      unfold delAt at hj ⊢
      by_cases hjk : j < k
      · simp only [hjk, ↓reduceIte]
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · simp only [hjk, ↓reduceIte]
        rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        congr 1; simp; omega
    unfold conjWord at h1 h2 ⊢
    rw [List.getElem_map, List.getElem_reverse]
    rw [hget_delAt w idx ((delAt w idx).length - 1 - i) hi (by omega)]
    rw [hget_delAt ((w.reverse).map (! ·)) (w.length - 1 - idx) i (by simp; omega) h2]
    simp only [hlen1]
    by_cases hlt : i < w.length - 1 - idx
    · have hge : ¬ (w.length - 1 - 1 - i < idx) := by omega
      simp only [hlt, hge, ↓reduceIte, List.getElem_map, List.getElem_reverse]
      congr 2; omega
    · have hlt' : w.length - 1 - 1 - i < idx := by omega
      simp only [hlt, hlt', ↓reduceIte, List.getElem_map, List.getElem_reverse]
      congr 2; omega

/-! ## Part 4: Theorem 1 — Even-Length Stability & Completeness -/

theorem delAt_length {w : List Bool} {idx : Nat} (hi : idx < w.length) :
    (delAt w idx).length = w.length - 1 := by
  unfold delAt; simp; omega

theorem bit_delAt {w : List Bool} {idx i : Nat} (hi : idx < w.length) (h : i < w.length - 1) :
    bit (delAt w idx) i = if i < idx then bit w i else bit w (i + 1) := by
  have hlen : (delAt w idx).length = w.length - 1 := delAt_length hi
  rw [bit_getD_lt (by omega)]
  unfold delAt
  by_cases hlt : i < idx
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_take, bit_getD_lt (by omega)]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_right (by simp; omega), List.getElem_drop, bit_getD_lt (by omega)]
    congr 1; simp; omega

theorem bit_take {w : List Bool} {n i : Nat} (h : i < n) (hn : n ≤ w.length) :
    bit (w.take n) i = bit w i := by
  rw [bit_getD_lt (by simp; omega), List.getElem_take, bit_getD_lt (by omega)]

theorem trimTrailingFalse_eq_take_lastMatch1 (u : List Bool) :
    trimTrailingFalse u = u.take (lastMatch1 (bit u) u.length) := by
  rcases lastMatch1_spec (bit u) u.length with ⟨h0, hall⟩ | ⟨hpos, hle, htr, hmax⟩
  · rw [h0, List.take_zero]
    have hu : u = List.replicate u.length false := by
      apply List.ext_getElem
      · simp
      · intro i h1 _
        rw [List.getElem_replicate]
        have := hall i h1
        rw [bit_getD_lt h1] at this
        exact this
    rw [hu]
    have h1 := trimTrailingFalse_append_replicate_false [] u.length
    simp only [List.nil_append] at h1
    exact h1
  · let L' := lastMatch1 (bit u) u.length
    have htake_eq : u = (u.take (L' - 1) ++ [true]) ++ List.replicate (u.length - L') false := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 _
        by_cases hlt1 : i < L' - 1
        · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_take]
        · by_cases heq : i = L' - 1
          · subst heq
            rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            have hidx : L' - 1 - (u.take (L' - 1)).length = 0 := by simp; omega
            simp only [hidx, List.getElem_cons_zero]
            rw [bit_getD_lt (by omega)] at htr
            exact htr
          · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
            have := hmax i (by omega) h1
            rw [bit_getD_lt h1] at this
            exact this
    have htakeL' : u.take L' = u.take (L' - 1) ++ [true] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 _
        rw [List.getElem_take]
        by_cases hlt1 : i < L' - 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        · have heq : i = L' - 1 := by simp at h1; omega
          subst heq
          rw [List.getElem_append_right (by simp; omega)]
          have hidx : L' - 1 - (u.take (L' - 1)).length = 0 := by simp; omega
          simp only [hidx, List.getElem_cons_zero]
          rw [bit_getD_lt (by omega)] at htr
          exact htr
    calc trimTrailingFalse u
        = trimTrailingFalse ((u.take (L' - 1) ++ [true]) ++ List.replicate (u.length - L') false) :=
            congrArg trimTrailingFalse htake_eq
      _ = trimTrailingFalse (u.take (L' - 1) ++ [true]) :=
            trimTrailingFalse_append_replicate_false _ _
      _ = u.take (L' - 1) ++ [true] :=
            trimTrailingFalse_append_true _
      _ = u.take L' := htakeL'.symm

theorem delTopRow_spec {w : List Bool} (hlen : 2 ≤ w.length) :
    (delTopRow w = [] ∧ ∀ i < w.length - 1, bit w i = false) ∨
    (∃ L', 0 < L' ∧ L' ≤ w.length - 1 ∧ delTopRow w = w.take L' ∧
      bit w (L' - 1) = true ∧ ∀ i, L' ≤ i → i < w.length - 1 → bit w i = false) := by
  unfold delTopRow
  let u := w.take (w.length - 1)
  have hulen : u.length = w.length - 1 := by simp [u]
  rw [trimTrailingFalse_eq_take_lastMatch1 u]
  rcases lastMatch1_spec (bit u) u.length with ⟨h0, hall⟩ | ⟨hpos, hle, htr, hmax⟩
  · left
    refine ⟨by rw [h0]; rfl, fun i hi => ?_⟩
    have := hall i (by omega)
    rwa [bit_take hi (by omega)] at this
  · right
    have hmin : min (lastMatch1 (bit u) u.length) (w.length - 1) = lastMatch1 (bit u) u.length := by omega
    refine ⟨lastMatch1 (bit u) u.length, hpos, by omega, ?_, ?_, ?_⟩
    · simp only [u, List.take_take]
      exact congrArg (fun n => w.take n) hmin
    · exact (bit_take (by omega) (by omega)).symm.trans htr
    · intro i h1 h2
      have := hmax i h1 (by omega)
      exact (bit_take h2 (by omega)).symm.trans this

theorem phi_allZero_lastOne {w : List Bool} (hlen : 2 ≤ w.length) (heven : w.length % 2 = 0)
    (h1 : bit w (w.length - 1) = true) (h0 : ∀ i < w.length - 1, bit w i = false) :
    phi w = 1 := by
  have hp : pStar1 w = 0 := by
    apply lastMatch1_eq_zero
    intro j hj
    by_cases hpar : j % 2 = 0
    · have hjlt : j < w.length - 1 := by omega
      simp [hpar, h0 j hjlt]
    · simp [hpar]
  by_cases hL2 : w.length = 2
  · have hq : qStar w = 2 := by
      unfold qStar; rw [hL2]
      apply firstMatch_eq_of_none
      intro j hj
      by_cases hpar : j % 2 = 1
      · have hj1 : j = 1 := by omega
        subst hj1
        have h1' : bit w 1 = true := by simpa [hL2] using h1
        simp [h1']
      · simp [hpar]
    have hz : zL w = 0 := by unfold zL; rw [hp]; exact countRange_empty (by omega)
    have ho : oR w = 0 := by unfold oR; rw [hq, hL2]; exact countRange_empty (by omega)
    have hk : kVal w = 1 := by unfold kVal; rw [hq, hp]
    unfold phi; rw [hz, ho, hk]
  · have hq : qStar w = 1 := by
      unfold qStar
      apply firstMatch_eq_of_some (by omega)
      · simp [h0 1 (by omega)]
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; rfl
    have hz : zL w = 0 := by unfold zL; rw [hp]; exact countRange_empty (by omega)
    have ho : oR w = 1 := by
      unfold oR; rw [hp, hq]
      apply countRange_one_point (j := w.length - 1) (by omega) (by omega)
      · simp [show (w.length - 1) % 2 = 1 by omega, h1]
      · intro i h1' h2' hne
        simp [h0 i (by omega)]
    have hk : kVal w = 0 := by unfold kVal; rw [hq, hp]
    unfold phi; rw [hz, ho, hk]

theorem delTopRow_flip {w : List Bool} (hlen : 2 ≤ w.length) (heven : w.length % 2 = 0)
    (_h0 : bit w 0 = false) (h1 : bit w (w.length - 1) = true) :
    (delTopRow w = [] → phi w = 1) ∧
    (delTopRow w ≠ [] → (delTopRow w).length % 2 = 0 → (phi (delTopRow w) + phi w) % 2 = 1) := by
  rcases delTopRow_spec hlen with ⟨hnil, hall⟩ | ⟨L', hL'pos, hL'le, htake, htr, hzero⟩
  · constructor
    · intro _; exact phi_allZero_lastOne hlen heven h1 hall
    · intro hne; exact absurd hnil hne
  · constructor
    · intro hnil
      have hlen' : (delTopRow w).length = L' := by rw [htake]; simp; omega
      rw [hnil] at hlen'; simp at hlen'; omega
    · intro _ heven'
      have hlen' : (delTopRow w).length = L' := by rw [htake]; simp; omega
      have hL'even : L' % 2 = 0 := by omega
      have hL'ge2 : 2 ≤ L' := by omega
      have hL'le2 : L' ≤ w.length - 2 := by omega
      have hbit' : ∀ i < L', bit (delTopRow w) i = bit w i := by
        intro i hi; rw [htake]; exact bit_take hi (by omega)
      have hp_eq : pStar1 (delTopRow w) = pStar1 w := by
        unfold pStar1
        rw [hlen']
        rcases lastMatch1_spec (fun i => decide (i % 2 = 0) && bit w i) w.length with
          ⟨h0p, hallp⟩ | ⟨hposp, hlep, htrp, hmaxp⟩
        · rw [h0p]
          apply lastMatch1_eq_zero
          intro j hj
          rw [hbit' j hj]
          exact hallp j (by omega)
        · rw [Bool.and_eq_true, decide_eq_true_eq] at htrp
          have hltL' : lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length - 1 < L' := by
            rcases Nat.lt_or_ge (lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length - 1) L' with h | hge'
            · exact h
            · have hlt1 : lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length - 1 < w.length - 1 := by omega
              have hz := hzero _ hge' hlt1
              rw [hz] at htrp; exact absurd htrp.2 Bool.false_ne_true
          have heq1 : lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length =
              (lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length - 1) + 1 := by omega
          rw [heq1]
          apply lastMatch1_eq_some hltL'
          · rw [hbit' _ hltL', Bool.and_eq_true, decide_eq_true_eq]; exact htrp
          · intro j hj1 hj2
            rw [hbit' j hj2]
            exact hmaxp j (by omega) (by omega)
      have hp_lt_L' : pStar1 w < L' := by
        rcases lastMatch1_spec (fun i => decide (i % 2 = 0) && bit w i) w.length with
          ⟨h0p, _⟩ | ⟨hposp, hlep, htrp, _⟩
        · unfold pStar1; omega
        · rw [Bool.and_eq_true, decide_eq_true_eq] at htrp
          unfold pStar1
          rcases Nat.lt_or_ge (lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length) L' with h | hge
          · exact h
          · have hlt1 : lastMatch1 (fun i => decide (i % 2 = 0) && bit w i) w.length - 1 < w.length - 1 := by omega
            have hz := hzero _ (by omega) hlt1
            rw [hz] at htrp; exact absurd htrp.2 Bool.false_ne_true
      by_cases hq_lt : qStar w < L'
      · -- Subcase 1: `qStar w < L' - 1`
        have hq_eq : qStar (delTopRow w) = qStar w := by
          unfold qStar; rw [hlen']
          rcases firstMatch_spec (fun i => decide (i % 2 = 1) && !bit w i) w.length with
            ⟨hL, _⟩ | ⟨hlt, htrq, hminq⟩
          · unfold qStar at hq_lt; omega
          · apply firstMatch_eq_of_some hq_lt
            · rw [hbit' _ hq_lt]; exact htrq
            · intro j hj; rw [hbit' j (by omega)]; exact hminq j hj
        have hz_eq : zL (delTopRow w) = zL w := by
          unfold zL; rw [hp_eq, hq_eq]
          apply countRange_congr
          intro i _ hi
          rw [hbit' i (by omega)]
        have hk_eq : kVal (delTopRow w) = kVal w := by
          unfold kVal; rw [hp_eq, hq_eq]
        have ho_eq : oR w = oR (delTopRow w) + 1 := by
          unfold oR; rw [hp_eq, hq_eq, hlen']
          have hmax_le : max (pStar1 w) (qStar w + 1) ≤ L' := by omega
          rw [countRange_split hmax_le (by omega : L' ≤ w.length)]
          have hleft : countRange (fun i => decide (i % 2 = 1) && bit w i)
              (max (pStar1 w) (qStar w + 1)) L' =
              countRange (fun i => decide (i % 2 = 1) && bit (delTopRow w) i)
              (max (pStar1 w) (qStar w + 1)) L' := by
            apply countRange_congr
            intro i _ hi; rw [hbit' i hi]
          have hright : countRange (fun i => decide (i % 2 = 1) && bit w i) L' w.length = 1 := by
            apply countRange_one_point (j := w.length - 1) (by omega) (by omega)
            · simp [show (w.length - 1) % 2 = 1 by omega, h1]
            · intro i h1' h2' hne
              simp [hzero i h1' (by omega)]
          rw [hleft, hright]
        unfold phi; rw [hz_eq, hk_eq, ho_eq]; omega
      · -- `L' ≤ qStar w`
        have hq_none' : ∀ j < L', (decide (j % 2 = 1) && !bit (delTopRow w) j) = false := by
          intro j hj
          rw [hbit' j hj]
          rcases firstMatch_spec (fun i => decide (i % 2 = 1) && !bit w i) w.length with
            ⟨_, hallq⟩ | ⟨_, _, hminq⟩
          · exact hallq j (by omega)
          · unfold qStar at hq_lt; exact hminq j (by omega)
        have hq' : qStar (delTopRow w) = L' := by
          unfold qStar; rw [hlen']; exact firstMatch_eq_of_none hq_none'
        by_cases hL'2 : L' = w.length - 2
        · -- Subcase 2: `L' = L - 2`
          have hq_w : qStar w = w.length := by
            unfold qStar
            apply firstMatch_eq_of_none
            intro j hj
            by_cases hjlt : j < L'
            · have := hq_none' j hjlt; rwa [hbit' j hjlt] at this
            · by_cases hpar : j % 2 = 1
              · have hjlast : j = w.length - 1 := by omega
                subst hjlast; simp [h1]
              · simp [hpar]
          have hz_eq : zL (delTopRow w) = zL w := by
            unfold zL; rw [hp_eq, hq', hq_w]
            have hmin1 : min (pStar1 w - 1) L' = pStar1 w - 1 := by omega
            have hmin2 : min (pStar1 w - 1) w.length = pStar1 w - 1 := by omega
            rw [hmin1, hmin2]
            apply countRange_congr
            intro i _ hi; rw [hbit' i (by omega)]
          have ho' : oR (delTopRow w) = 0 := by
            unfold oR; rw [hq', hlen']; exact countRange_empty (by omega)
          have ho_w : oR w = 0 := by
            unfold oR; rw [hq_w]; exact countRange_empty (by omega)
          have hk_eq : kVal w = kVal (delTopRow w) + 1 := by
            unfold kVal; rw [hp_eq, hq', hq_w]; omega
          unfold phi; rw [hz_eq, ho', ho_w, hk_eq]; omega
        · -- Subcase 3: `L' ≤ L - 4`
          have hq_w : qStar w = L' + 1 := by
            unfold qStar
            apply firstMatch_eq_of_some (by omega)
            · simp [show (L' + 1) % 2 = 1 by omega, hzero (L' + 1) (by omega) (by omega)]
            · intro j hj
              by_cases hjlt : j < L'
              · have := hq_none' j hjlt; rwa [hbit' j hjlt] at this
              · have hjL' : j = L' := by omega
                rw [hjL']; simp [show ¬ (L' % 2 = 1) by omega]
          have hz_eq : zL (delTopRow w) = zL w := by
            unfold zL; rw [hp_eq, hq', hq_w]
            have hmin1 : min (pStar1 w - 1) L' = pStar1 w - 1 := by omega
            have hmin2 : min (pStar1 w - 1) (L' + 1) = pStar1 w - 1 := by omega
            rw [hmin1, hmin2]
            apply countRange_congr
            intro i _ hi; rw [hbit' i (by omega)]
          have hk_eq : kVal (delTopRow w) = kVal w := by
            unfold kVal; rw [hp_eq, hq', hq_w]; omega
          have ho' : oR (delTopRow w) = 0 := by
            unfold oR; rw [hq', hlen']; exact countRange_empty (by omega)
          have ho_w : oR w = 1 := by
            unfold oR; rw [hq_w]
            apply countRange_one_point (j := w.length - 1) (by omega) (by omega)
            · simp [show (w.length - 1) % 2 = 1 by omega, h1]
            · intro i h1' h2' hne
              simp [hzero i (by omega) (by omega)]
          unfold phi; rw [hz_eq, hk_eq, ho', ho_w]; omega

theorem delLeftCol_flip {w : List Bool} (hlen : 2 ≤ w.length) (heven : w.length % 2 = 0)
    (h0 : bit w 0 = false) (h1 : bit w (w.length - 1) = true) :
    (delLeftCol w = [] → phi w = 1) ∧
    (delLeftCol w ≠ [] → (delLeftCol w).length % 2 = 0 → (phi (delLeftCol w) + phi w) % 2 = 1) := by
  have hv : ValidWord (conjWord w) := conjWord_valid (Or.inr ⟨hlen, h0, h1⟩)
  rcases hv with hnil | ⟨hlen', h0', h1'⟩
  · have : (conjWord w).length = 0 := by rw [hnil]; rfl
    rw [conjWord_length] at this; omega
  · have heven' : (conjWord w).length % 2 = 0 := by rw [conjWord_length]; exact heven
    have hflip := delTopRow_flip hlen' heven' h0' h1'
    rw [← conjWord_delLeftCol] at hflip
    constructor
    · intro hlc
      have hcw : conjWord (delLeftCol w) = [] := by rw [hlc]; rfl
      have hphi := hflip.1 hcw
      rwa [phi_conjWord heven] at hphi
    · intro hne heven_lc
      have hne' : conjWord (delLeftCol w) ≠ [] := by
        intro hnil
        have : (conjWord (delLeftCol w)).length = 0 := by rw [hnil]; rfl
        rw [conjWord_length] at this
        exact hne (List.eq_nil_of_length_eq_zero this)
      have heven_lc' : (conjWord (delLeftCol w)).length % 2 = 0 := by
        rw [conjWord_length]; exact heven_lc
      have hphi := hflip.2 hne' heven_lc'
      rwa [phi_conjWord heven_lc, phi_conjWord heven] at hphi

theorem isPStar_stable {w w' : List Bool} (hv : ValidWord w) (hp : IsPStar w)
    (hmove : WordMove w w') : ¬ IsPStar w' := by
  rcases hmove with ⟨hwne, htop | hleft | ⟨idx, h0, hlt, rfl⟩⟩
  · rcases hv with rfl | ⟨hlen, hb0, hb1⟩
    · exact absurd rfl hwne
    · rcases hp with rfl | ⟨heven, hphi0⟩
      · exact absurd rfl hwne
      · have hflip := delTopRow_flip hlen heven hb0 hb1
        subst htop
        rintro (hnil | ⟨heven', hphi0'⟩)
        · have := hflip.1 hnil; omega
        · by_cases hnil' : delTopRow w = []
          · have := hflip.1 hnil'; omega
          · have := hflip.2 hnil' heven'; omega
  · rcases hv with rfl | ⟨hlen, hb0, hb1⟩
    · exact absurd rfl hwne
    · rcases hp with rfl | ⟨heven, hphi0⟩
      · exact absurd rfl hwne
      · have hflip := delLeftCol_flip hlen heven hb0 hb1
        subst hleft
        rintro (hnil | ⟨heven', hphi0'⟩)
        · have := hflip.1 hnil; omega
        · by_cases hnil' : delLeftCol w = []
          · have := hflip.1 hnil'; omega
          · have := hflip.2 hnil' heven'; omega
  · rcases hv with rfl | ⟨hlen, _, _⟩
    · exact absurd rfl hwne
    · rcases hp with rfl | ⟨heven, _⟩
      · exact absurd rfl hwne
      · rintro (hnil | ⟨heven', _⟩)
        · have hdl : (delAt w idx).length = w.length - 1 := delAt_length (by omega)
          rw [hnil] at hdl; simp at hdl; omega
        · have hdl : (delAt w idx).length = w.length - 1 := delAt_length (by omega)
          omega

theorem phi_lt_two (w : List Bool) : phi w < 2 := Nat.mod_lt _ (by omega)

theorem isPStar_even_complete {w : List Bool} (hlen : 2 ≤ w.length) (heven : w.length % 2 = 0)
    (h0 : bit w 0 = false) (h1 : bit w (w.length - 1) = true) (hphi : phi w = 1) :
    ∃ w', WordMove w w' ∧ IsPStar w' := by
  have hwne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have htop := delTopRow_flip hlen heven h0 h1
  have hleft := delLeftCol_flip hlen heven h0 h1
  by_cases ht_nil : delTopRow w = []
  · exact ⟨[], ⟨hwne, Or.inl ht_nil.symm⟩, Or.inl rfl⟩
  · by_cases ht_even : (delTopRow w).length % 2 = 0
    · have hph' := htop.2 ht_nil ht_even
      have hlt2 := phi_lt_two (delTopRow w)
      exact ⟨delTopRow w, ⟨hwne, Or.inl rfl⟩, Or.inr ⟨ht_even, by omega⟩⟩
    · by_cases hl_nil : delLeftCol w = []
      · exact ⟨[], ⟨hwne, Or.inr (Or.inl hl_nil.symm)⟩, Or.inl rfl⟩
      · by_cases hl_even : (delLeftCol w).length % 2 = 0
        · have hph' := hleft.2 hl_nil hl_even
          have hlt2 := phi_lt_two (delLeftCol w)
          exact ⟨delLeftCol w, ⟨hwne, Or.inr (Or.inl rfl)⟩, Or.inr ⟨hl_even, by omega⟩⟩
        · -- Both `delTopRow w` and `delLeftCol w` are nonempty of odd length ⇒ `phi w = 0`, contradiction!
          exfalso
          rcases delTopRow_spec hlen with ⟨hnil, _⟩ | ⟨L1, hL1pos, hL1le, htake1, htr1, hzero1⟩
          · exact ht_nil hnil
          · have hL1len : (delTopRow w).length = L1 := by rw [htake1]; simp; omega
            have hL1odd : L1 % 2 = 1 := by omega
            -- `p* = L1 - 1` (even), `bit w (L1 - 1) = true`, and no `true` in `[L1, L - 1)`
            have hp_eq : pStar1 w = L1 := by
              unfold pStar1
              have hsub : L1 = (L1 - 1) + 1 := by omega
              rw [hsub]
              apply lastMatch1_eq_some (by omega)
              · simp [show (L1 - 1) % 2 = 0 by omega, htr1]
              · intro j hj1 hj2
                by_cases hpar : j % 2 = 0
                · simp [hpar, hzero1 j (by omega) (by omega)]
                · simp [hpar]
            have hL1ge3 : 3 ≤ L1 := by
              rcases Nat.lt_or_ge L1 3 with hlt | h
              · have h0' : L1 - 1 = 0 := by omega
                rw [h0', h0] at htr1; cases htr1
              · exact h
            -- Mirror for `delLeftCol w` via `delTopRow (conjWord w)`
            have hcw_len : (conjWord w).length = w.length := conjWord_length w
            rcases delTopRow_spec (w := conjWord w) (by omega) with
              ⟨hnil2, _⟩ | ⟨L2, hL2pos, hL2le, htake2, htr2, hzero2⟩
            · rw [← conjWord_delLeftCol] at hnil2
              have : (conjWord (delLeftCol w)).length = 0 := by rw [hnil2]; rfl
              rw [conjWord_length] at this
              exact hl_nil (List.eq_nil_of_length_eq_zero this)
            · have hL2len : (delLeftCol w).length = L2 := by
                have := congrArg List.length htake2
                rw [← conjWord_delLeftCol, conjWord_length, List.length_take, hcw_len] at this
                omega
              have hL2odd : L2 % 2 = 1 := by omega
              have hL2ge3 : 3 ≤ L2 := by
                rcases Nat.lt_or_ge L2 3 with hlt | h
                · have h0' : L2 - 1 = 0 := by omega
                  rw [h0', bit_conjWord (by omega), Nat.sub_zero, h1] at htr2; cases htr2
                · exact h
              -- On `w`, `q* = w.length - L2` (odd, `< L - 1`), `bit w q* = false`, all `i ∈ (0, q*)` are `true`!
              have hall_true_left : ∀ i, 0 < i → i < w.length - L2 → bit w i = true := by
                intro i hi1 hi2
                have hz := hzero2 (w.length - 1 - i) (by omega) (by omega)
                rw [bit_conjWord (by omega)] at hz
                have hidx : w.length - 1 - (w.length - 1 - i) = i := by omega
                rw [hidx] at hz
                cases hb : bit w i <;> simp_all
              have hq_false : bit w (w.length - L2) = false := by
                rw [bit_conjWord (by omega)] at htr2
                have hidx : w.length - 1 - (L2 - 1) = w.length - L2 := by omega
                rw [hidx] at htr2
                cases hb : bit w (w.length - L2) <;> simp_all
              have hq_eq : qStar w = w.length - L2 := by
                unfold qStar
                apply firstMatch_eq_of_some (by omega)
                · simp [show (w.length - L2) % 2 = 1 by omega, hq_false]
                · intro j hj
                  by_cases hj0 : j = 0
                  · subst hj0; rfl
                  · simp [hall_true_left j (by omega) hj]
              -- Must have `qStar w ≤ L1` (otherwise `L1` is odd `< qStar w` so `bit w L1 = true`, contradicting `hzero1`)
              have hq_le_p : w.length - L2 ≤ L1 := by
                rcases Nat.lt_or_ge L1 (w.length - L2) with hgt | h
                · have htr_L1 := hall_true_left L1 (by omega) (by omega)
                  have hfz_L1 := hzero1 L1 (Nat.le_refl _) (by omega)
                  rw [htr_L1] at hfz_L1; cases hfz_L1
                · exact h
              have hk0 : kVal w = 0 := by unfold kVal; rw [hq_eq, hp_eq]; omega
              have hz1 : zL w = 1 := by
                unfold zL; rw [hp_eq, hq_eq]
                apply countRange_one_point (j := 0) (by omega) (by omega)
                · simp [h0]
                · intro i h1' h2' hne
                  simp [hall_true_left i (by omega) (by omega)]
              have ho1 : oR w = 1 := by
                unfold oR; rw [hp_eq, hq_eq]
                apply countRange_one_point (j := w.length - 1) (by omega) (by omega)
                · simp [show (w.length - 1) % 2 = 1 by omega, h1]
                · intro i h1' h2' hne
                  simp [hzero1 i (by omega) (by omega)]
              unfold phi at hphi; rw [hz1, ho1, hk0] at hphi; omega

/-! ## Part 5: Theorem 2 — Odd-Length Completeness -/

theorem lastMatch1_gt_of_countRange_pos {P : Nat → Bool} {lo hi : Nat}
    (hpos : 0 < countRange P lo hi) : lo < lastMatch1 P hi := by
  rcases lastMatch1_spec P hi with ⟨h0, hall⟩ | ⟨_, _, _, hmax⟩
  · have hzero : countRange P lo hi = 0 := countRange_zero_of_false (fun i _ h2 => hall i h2)
    omega
  · rcases Nat.lt_or_ge lo (lastMatch1 P hi) with h | hge
    · exact h
    · have hzero : countRange P lo hi = 0 :=
        countRange_zero_of_false (fun i h1 h2 => hmax i (by omega) h2)
      omega

theorem odd_case_B0 {w : List Bool} (hlen : 5 ≤ w.length) (hodd : w.length % 2 = 1)
    (h0 : bit w 0 = false) (h1 : bit w (w.length - 1) = true)
    (hall_odd_false : ∀ i < w.length, i % 2 = 1 → bit w i = false)
    (hex_true : ∃ j, 0 < j ∧ j < w.length - 1 ∧ bit w j = true) :
    IsPStar (delAt w (w.length - 2)) := by
  let L := w.length
  have h1L : bit w (L - 1) = true := h1
  let w' := delAt w (L - 2)
  have hlen' : w'.length = L - 1 := delAt_length (by omega)
  have heven' : w'.length % 2 = 0 := by omega
  have hbit' : ∀ i < L - 1, bit w' i = if i < L - 2 then bit w i else bit w (i + 1) :=
    fun i hi => bit_delAt (by omega) hi
  -- Find `j_max = lastMatch1 (even true) (L - 2) - 1`
  let Pe : Nat → Bool := fun i => decide (i % 2 = 0) && bit w i
  have hpe_pos : 0 < lastMatch1 Pe (L - 2) := by
    rcases hex_true with ⟨j, hj1, hj2, hjt⟩
    have hjeven : j % 2 = 0 := by
      rcases Nat.lt_or_ge (j % 2) 1 with h | h
      · omega
      · have hjodd : j % 2 = 1 := by omega
        have := hall_odd_false j (by omega) hjodd
        rw [this] at hjt; cases hjt
    have hjlt : j < L - 2 := by omega
    rcases lastMatch1_spec Pe (L - 2) with ⟨_, hall⟩ | ⟨hpos, _, _, _⟩
    · have := hall j hjlt
      simp [Pe, hjeven, hjt] at this
    · exact hpos
  rcases lastMatch1_spec Pe (L - 2) with ⟨h0', _⟩ | ⟨_, hle, htr, hmax⟩
  · omega
  · rw [Bool.and_eq_true, decide_eq_true_eq] at htr
    let jmax := lastMatch1 Pe (L - 2) - 1
    have hjmax_even : jmax % 2 = 0 := htr.1
    have hjmax_true : bit w jmax = true := htr.2
    have hjmax_pos : 2 ≤ jmax := by
      rcases Nat.lt_or_ge jmax 2 with hlt | hge
      · have hj0 : jmax = 0 := by omega
        rw [hj0, h0] at hjmax_true; cases hjmax_true
      · exact hge
    have hq' : qStar w' = 1 := by
      unfold qStar; rw [hlen']
      apply firstMatch_eq_of_some (by omega)
      · rw [hbit' 1 (by omega)]
        simp [show 1 < L - 2 by omega, hall_odd_false 1 (by omega) (by omega)]
      · intro j hj
        have hj0 : j = 0 := by omega
        rw [hj0]; rfl
    have hp' : pStar1 w' = jmax + 1 := by
      unfold pStar1; rw [hlen']
      apply lastMatch1_eq_some (by omega)
      · rw [hbit' jmax (by omega)]
        simp [show jmax < L - 2 by omega, hjmax_even, hjmax_true]
      · intro j hj1 hj2
        by_cases hpar : j % 2 = 0
        · have hjlt : j < L - 2 := by omega
          rw [hbit' j hj2]
          simp only [hjlt, ↓reduceIte]
          exact hmax j (by omega) hjlt
        · simp [hpar]
    have hz' : zL w' = 1 := by
      unfold zL; rw [hp', hq']
      apply countRange_one_point (j := 0) (by omega) (by omega)
      · rw [hbit' 0 (by omega)]
        simp [show 0 < L - 2 by omega, h0]
      · intro i h1' h2' hne; omega
    have ho' : oR w' = 1 := by
      unfold oR; rw [hp', hq', hlen']
      apply countRange_one_point (j := L - 2) (by omega) (by omega)
      · rw [hbit' (L - 2) (by omega)]
        simp [show (L - 2) % 2 = 1 by omega, show L - 2 + 1 = L - 1 by omega, h1L]
      · intro i h1' h2' hne
        have hilt : i < L - 2 := by omega
        by_cases hpar : i % 2 = 1
        · rw [hbit' i h2']
          simp [hilt, hpar, hall_odd_false i (by omega) hpar]
        · simp [hpar]
    have hk' : kVal w' = 0 := by unfold kVal; rw [hq', hp']; omega
    right
    refine ⟨heven', ?_⟩
    unfold phi; rw [hz', ho', hk']

theorem odd_case_A_right {w : List Bool} (hlen : 5 ≤ w.length) (hodd : w.length % 2 = 1)
    (h1 : bit w (w.length - 1) = true)
    {qL pR : Nat}
    (hqL_odd : qL % 2 = 1) (hpR_odd : pR % 2 = 1)
    (hqL_lt_pR : qL < pR) (hpR_lt : pR < w.length)
    (hqL_false : bit w qL = false)
    (hqL_min : ∀ j < qL, j % 2 = 1 → bit w j = true)
    (hpR_max : ∀ j, pR < j → j < w.length → j % 2 = 1 → bit w j = false)
    (hA_odd : countRange (fun i => decide (i % 2 = 0) && !bit w i) 0 qL % 2 = 1)
    (hB_ge2 : 2 ≤ countRange (fun i => decide (i % 2 = 0) && bit w i) (pR + 1) w.length) :
    IsPStar (delAt w (w.length - 2)) := by
  let L := w.length
  have h1L : bit w (L - 1) = true := h1
  let w' := delAt w (L - 2)
  have hlen' : w'.length = L - 1 := delAt_length (by omega)
  have heven' : w'.length % 2 = 0 := by omega
  have hbit' : ∀ i < L - 1, bit w' i = if i < L - 2 then bit w i else bit w (i + 1) :=
    fun i hi => bit_delAt (by omega) hi
  -- Since `B ≥ 2` and `i = L - 1` is the only even index in `[L - 2, L)`, `countRange ... (pR + 1) (L - 2) ≥ 1`
  let Pe : Nat → Bool := fun i => decide (i % 2 = 0) && bit w i
  have hB_ge2' : 2 ≤ countRange Pe (pR + 1) L := hB_ge2
  have hB_tail : countRange Pe (L - 2) L = 1 := by
    apply countRange_one_point (j := L - 1) (by omega) (by omega)
    · simp [Pe, show (L - 1) % 2 = 0 by omega, h1L]
    · intro i h1' h2' hne
      have hi : i = L - 2 := by omega
      rw [hi]; simp [Pe, show ¬ ((L - 2) % 2 = 0) by omega]
  have hB_body : 0 < countRange Pe (pR + 1) (L - 2) := by
    rcases Nat.lt_or_ge (pR + 1) (L - 2) with hlt | hge
    · have hsp := countRange_split (P := Pe) (by omega : pR + 1 ≤ L - 2) (by omega : L - 2 ≤ L)
      omega
    · have hge' : countRange Pe (pR + 1) L ≤ 1 := by
        have h1' : countRange Pe (L - 2) L =
            countRange Pe (L - 2) (pR + 1) + countRange Pe (pR + 1) L :=
          countRange_split (by omega) (by omega)
        omega
      omega
  have hlm_gt : pR + 1 < lastMatch1 Pe (L - 2) := lastMatch1_gt_of_countRange_pos hB_body
  rcases lastMatch1_spec Pe (L - 2) with ⟨h0', _⟩ | ⟨_, hle, htr, hmax⟩
  · omega
  · rw [Bool.and_eq_true, decide_eq_true_eq] at htr
    let jmax := lastMatch1 Pe (L - 2) - 1
    have hjmax_even : jmax % 2 = 0 := htr.1
    have hjmax_true : bit w jmax = true := htr.2
    have hq' : qStar w' = qL := by
      unfold qStar; rw [hlen']
      apply firstMatch_eq_of_some (by omega)
      · rw [hbit' qL (by omega)]
        simp [show qL < L - 2 by omega, hqL_odd, hqL_false]
      · intro j hj
        by_cases hpar : j % 2 = 1
        · rw [hbit' j (by omega)]
          simp [show j < L - 2 by omega, hpar, hqL_min j hj hpar]
        · simp [hpar]
    have hp' : pStar1 w' = jmax + 1 := by
      unfold pStar1; rw [hlen']
      apply lastMatch1_eq_some (by omega)
      · rw [hbit' jmax (by omega)]
        simp [show jmax < L - 2 by omega, hjmax_even, hjmax_true]
      · intro j hj1 hj2
        by_cases hpar : j % 2 = 0
        · have hjlt : j < L - 2 := by omega
          rw [hbit' j hj2]
          simp only [hjlt, ↓reduceIte]
          exact hmax j (by omega) hjlt
        · simp [hpar]
    have hz' : zL w' = countRange (fun i => decide (i % 2 = 0) && !bit w i) 0 qL := by
      unfold zL; rw [hp', hq']
      have hmin : min (jmax + 1 - 1) qL = qL := by omega
      rw [hmin]
      apply countRange_congr
      intro i _ hi
      rw [hbit' i (by omega)]
      simp [show i < L - 2 by omega]
    have ho' : oR w' = 1 := by
      unfold oR; rw [hp', hq', hlen']
      apply countRange_one_point (j := L - 2) (by omega) (by omega)
      · rw [hbit' (L - 2) (by omega)]
        simp [show (L - 2) % 2 = 1 by omega, show L - 2 + 1 = L - 1 by omega, h1L]
      · intro i h1' h2' hne
        have hilt : i < L - 2 := by omega
        by_cases hpar : i % 2 = 1
        · rw [hbit' i h2']
          simp [hilt, hpar, hpR_max i (by omega) (by omega) hpar]
        · simp [hpar]
    have hk' : kVal w' = 0 := by unfold kVal; rw [hq', hp']; omega
    right
    refine ⟨heven', ?_⟩
    unfold phi; rw [hz', ho', hk']; omega

theorem odd_case_B1_true {w : List Bool} (hlen : 5 ≤ w.length) (hodd : w.length % 2 = 1)
    (h0 : bit w 0 = false) (h1 : bit w (w.length - 1) = true)
    {m : Nat} (hm_even : m % 2 = 0) (hm_lo : 2 ≤ m) (hm_hi : m ≤ w.length - 3)
    (hm_true : bit w m = true)
    (hodd_left : ∀ j < m, j % 2 = 1 → bit w j = true)
    (hodd_right : ∀ j, m < j → j < w.length → j % 2 = 1 → bit w j = false) :
    ∃ idx, 0 < idx ∧ idx + 1 < w.length ∧ IsPStar (delAt w idx) := by
  let L := w.length
  have h1L : bit w (L - 1) = true := h1
  let Pa : Nat → Bool := fun i => decide (i % 2 = 0) && !bit w i
  let Pb : Nat → Bool := fun i => decide (i % 2 = 0) && bit w i
  let A := countRange Pa 0 m
  let B := countRange Pb (m + 1) L
  have hA_ge1 : 1 ≤ A := by
    have hsp := countRange_split (P := Pa) (by omega : 0 ≤ 1) (by omega : 1 ≤ m)
    have h0c : countRange Pa 0 1 = 1 := by
      rw [countRange_succ_right (Nat.le_refl 0), countRange_empty (Nat.le_refl 0)]
      simp [Pa, h0]
    omega
  have hB_ge1 : 1 ≤ B := by
    have hsp := countRange_split (P := Pb) (by omega : m + 1 ≤ L - 1) (by omega : L - 1 ≤ L)
    have h1c : countRange Pb (L - 1) L = 1 := by
      apply countRange_one_point (j := L - 1) (by omega) (by omega)
      · simp [Pb, show (L - 1) % 2 = 0 by omega, h1L]
      · intro i _ _ hne; omega
    omega
  by_cases hA2 : 2 ≤ A
  · -- Subcase B1a: `A ≥ 2`. Compare `w1 = delAt w m` and `w2 = delAt w e0`.
    have hA_body : 0 < countRange Pa 1 m := by
      have hsp := countRange_split (P := Pa) (by omega : 0 ≤ 1) (by omega : 1 ≤ m)
      have h0c : countRange Pa 0 1 = 1 := by
        rw [countRange_succ_right (Nat.le_refl 0), countRange_empty (Nat.le_refl 0)]
        simp [Pa, h0]
      omega
    have he0_gt : 1 < lastMatch1 Pa m := lastMatch1_gt_of_countRange_pos hA_body
    rcases lastMatch1_spec Pa m with ⟨h0', _⟩ | ⟨_, hle, htr, hmax⟩
    · omega
    · rw [Bool.and_eq_true, decide_eq_true_eq] at htr
      let e0 := lastMatch1 Pa m - 1
      have he0_even : e0 % 2 = 0 := htr.1
      have he0_false : bit w e0 = false := by
        have h := htr.2; change !bit w e0 = true at h
        cases hb : bit w e0 <;> simp_all
      have he0_lo : 2 ≤ e0 := by omega
      have he0_hi : e0 ≤ m - 2 := by omega
      have hband_true : ∀ j, e0 < j → j ≤ m → bit w j = true := by
        intro j hj1 hj2
        by_cases hjm : j = m
        · rw [hjm]; exact hm_true
        · by_cases hpar : j % 2 = 1
          · exact hodd_left j (by omega) hpar
          · have hpar0 : j % 2 = 0 := by omega
            have hmf := hmax j (by omega) (by omega)
            simp [Pa, hpar0] at hmf
            exact hmf
      let w1 := delAt w m
      let w2 := delAt w e0
      have hlen1 : w1.length = L - 1 := delAt_length (by omega)
      have hlen2 : w2.length = L - 1 := delAt_length (by omega)
      have heven1 : w1.length % 2 = 0 := by omega
      have heven2 : w2.length % 2 = 0 := by omega
      have hbit1 : ∀ i < L - 1, bit w1 i = if i < m then bit w i else bit w (i + 1) :=
        fun i hi => bit_delAt (by omega) hi
      have hbit2 : ∀ i < L - 1, bit w2 i = if i < e0 then bit w i else bit w (i + 1) :=
        fun i hi => bit_delAt (by omega) hi
      -- `w1` and `w2` agree everywhere except `e0` (`bit w1 e0 = false`, `bit w2 e0 = true`)
      have hdiff_other : ∀ i < L - 1, i ≠ e0 → bit w1 i = bit w2 i := by
        intro i hi hne
        rw [hbit1 i hi, hbit2 i hi]
        by_cases hlt_e : i < e0
        · have hlt_m : i < m := by omega
          simp [hlt_e, hlt_m]
        · by_cases hlt_m : i < m
          · simp only [hlt_m, hlt_e, ↓reduceIte]
            rw [hband_true i (by omega) (by omega), hband_true (i + 1) (by omega) (by omega)]
          · simp [hlt_m, hlt_e]
      have hw1_e0 : bit w1 e0 = false := by
        rw [hbit1 e0 (by omega)]; simp [show e0 < m by omega, he0_false]
      have hw2_e0 : bit w2 e0 = true := by
        rw [hbit2 e0 (by omega)]; simp [hband_true (e0 + 1) (by omega) (by omega)]
      -- `qStar w1 = qStar w2` and `m < qStar w1`
      have hq_eq : qStar w1 = qStar w2 := by
        unfold qStar; rw [hlen1, hlen2]
        rcases firstMatch_spec (fun i => decide (i % 2 = 1) && !bit w2 i) (L - 1) with
          ⟨hL, hall⟩ | ⟨hlt, htrq, hminq⟩
        · rw [hL]
          apply firstMatch_eq_of_none
          intro j hj
          by_cases hpar : j % 2 = 1
          · rw [hdiff_other j hj (by omega)]; exact hall j hj
          · simp [hpar]
        · apply firstMatch_eq_of_some hlt
          · rw [Bool.and_eq_true, decide_eq_true_eq] at htrq
            rw [hdiff_other _ hlt (by omega), Bool.and_eq_true, decide_eq_true_eq]; exact htrq
          · intro j hj
            by_cases hpar : j % 2 = 1
            · rw [hdiff_other j (by omega) (by omega)]; exact hminq j hj
            · simp [hpar]
      have hq_gt_m : m < qStar w1 := by
        rcases firstMatch_spec (fun i => decide (i % 2 = 1) && !bit w1 i) (L - 1) with
          ⟨hL, _⟩ | ⟨hlt, htrq, _⟩
        · unfold qStar; rw [hlen1, hL]; omega
        · unfold qStar; rw [hlen1]
          rw [Bool.and_eq_true, decide_eq_true_eq] at htrq
          rcases Nat.lt_or_ge m (firstMatch (fun i => decide (i % 2 = 1) && !bit w1 i) (L - 1)) with h | hle'
          · exact h
          · have hltm : firstMatch (fun i => decide (i % 2 = 1) && !bit w1 i) (L - 1) < m := by omega
            have hb := hbit1 _ hlt
            simp only [hltm, ↓reduceIte] at hb
            have ht := hodd_left _ hltm htrq.1
            rw [hb, ht] at htrq; cases htrq.2
      -- `pStar1 w2 = m - 1`
      have hp2 : pStar1 w2 = m - 1 := by
        unfold pStar1; rw [hlen2]
        have hsub : m - 1 = (m - 2) + 1 := by omega
        rw [hsub]
        apply lastMatch1_eq_some (by omega)
        · rw [hbit2 (m - 2) (by omega)]
          simp only [show ¬ (m - 2 < e0) by omega, ↓reduceIte]
          simp [show (m - 2) % 2 = 0 by omega, show m - 2 + 1 = m - 1 by omega,
            hband_true (m - 1) (by omega) (by omega)]
        · intro j hj1 hj2
          by_cases hpar : j % 2 = 0
          · rw [hbit2 j hj2]
            simp only [show ¬ (j < e0) by omega, ↓reduceIte]
            simp [hpar, hodd_right (j + 1) (by omega) (by omega) (by omega)]
          · simp [hpar]
      -- `oR w1 = oR w2` (since `pStar1 w1 ≤ m - 1 < m + 1 ≤ qStar w1`)
      have hp1_le : pStar1 w1 ≤ m - 1 := by
        unfold pStar1; rw [hlen1]
        rcases lastMatch1_spec (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) with
          ⟨h0p, _⟩ | ⟨_, hlep, htrp, _⟩
        · omega
        · rw [Bool.and_eq_true, decide_eq_true_eq] at htrp
          rcases Nat.lt_or_ge (lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1)) m with h | hge
          · omega
          · have hge' : m ≤ lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) - 1 := by omega
            have hlt_lm : lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) - 1 < L - 2 := by omega
            have hb := hbit1 (lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) - 1) (by omega)
            simp only [show ¬ (lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) - 1 < m) by omega,
              ↓reduceIte] at hb
            have hf := hodd_right (lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) - 1 + 1)
              (by omega) (by omega) (by omega)
            rw [hb, hf] at htrp; cases htrp.2
      have ho_eq : oR w1 = oR w2 := by
        unfold oR; rw [hlen1, hlen2, hq_eq]
        have hmax1 : max (pStar1 w1) (qStar w2 + 1) = qStar w2 + 1 := by omega
        have hmax2 : max (pStar1 w2) (qStar w2 + 1) = qStar w2 + 1 := by omega
        rw [hmax1, hmax2]
        apply countRange_congr
        intro i h1' h2'
        by_cases hpar : i % 2 = 1
        · rw [hdiff_other i h2' (by omega)]
        · simp [hpar]
      -- Now show `(phi w1 + phi w2) % 2 = 1`
      have hflip : (phi w1 + phi w2) % 2 = 1 := by
        by_cases he0_lt : e0 < m - 2
        · have hp1 : pStar1 w1 = m - 1 := by
            unfold pStar1; rw [hlen1]
            have hsub : m - 1 = (m - 2) + 1 := by omega
            rw [hsub]
            apply lastMatch1_eq_some (by omega)
            · rw [hbit1 (m - 2) (by omega)]
              simp [show m - 2 < m by omega, show (m - 2) % 2 = 0 by omega,
                hband_true (m - 2) (by omega) (by omega)]
            · intro j hj1 hj2
              by_cases hpar : j % 2 = 0
              · rw [hbit1 j hj2]
                simp only [show ¬ (j < m) by omega, ↓reduceIte]
                simp [hpar, hodd_right (j + 1) (by omega) (by omega) (by omega)]
              · simp [hpar]
          have hk_eq : kVal w1 = kVal w2 := by unfold kVal; rw [hq_eq, hp1, hp2]
          have hz_eq : zL w1 = zL w2 + 1 := by
            unfold zL; rw [hq_eq, hp1, hp2]
            have hmin : min (m - 1 - 1) (qStar w2) = m - 2 := by omega
            rw [hmin]
            apply countRange_point_flip (j := e0) (by omega) (by omega)
            · simp [he0_even, hw1_e0]
            · simp [he0_even, hw2_e0]
            · intro i _ hi hne; rw [hdiff_other i (by omega) hne]
          unfold phi; rw [hz_eq, ho_eq, hk_eq]; omega
        · -- `e0 = m - 2`
          have he0_eq : e0 = m - 2 := by omega
          have hp1_lt : pStar1 w1 ≤ m - 3 := by
            rcases lastMatch1_spec (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) with
              ⟨h0p, _⟩ | ⟨_, hlep, htrp, _⟩
            · unfold pStar1; rw [hlen1, h0p]; omega
            · rw [Bool.and_eq_true, decide_eq_true_eq] at htrp
              unfold pStar1; rw [hlen1]
              have hle1 : lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) ≤ m - 1 := by
                unfold pStar1 at hp1_le; rw [hlen1] at hp1_le; exact hp1_le
              have hne_m1 : lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) ≠ m - 1 := by
                intro heq
                rw [heq] at htrp
                have hidx : m - 1 - 1 = e0 := by omega
                rw [hidx, hw1_e0] at htrp; cases htrp.2
              omega
          have hk_diff : kVal w1 = kVal w2 + (m / 2 - (pStar1 w1 + 1) / 2) := by
            unfold kVal; rw [hq_eq, hp2]; omega
          -- Compare `zL w2` and `zL w1`
          have hz_diff : zL w2 = zL w1 + (m / 2 - (pStar1 w1 + 1) / 2 - 1) := by
            unfold zL; rw [hq_eq, hp2]
            have hmin2 : min (m - 1 - 1) (qStar w2) = m - 2 := by omega
            have hmin1 : min (pStar1 w1 - 1) (qStar w2) = pStar1 w1 - 1 := by omega
            rw [hmin2, hmin1]
            rw [countRange_split (by omega : 0 ≤ pStar1 w1 - 1) (by omega : pStar1 w1 - 1 ≤ m - 2)]
            have hleft : countRange (fun i => decide (i % 2 = 0) && !bit w2 i) 0 (pStar1 w1 - 1) =
                countRange (fun i => decide (i % 2 = 0) && !bit w1 i) 0 (pStar1 w1 - 1) := by
              apply countRange_congr
              intro i _ hi; rw [hdiff_other i (by omega) (by omega)]
            rw [hleft]
            rcases lastMatch1_spec (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) with
              ⟨h0p, hallp⟩ | ⟨hposp, hlep, htrp, hmaxp⟩
            · have hp1z : pStar1 w1 = 0 := by unfold pStar1; rw [hlen1, h0p]
              rw [hp1z]
              have hright : countRange (fun i => decide (i % 2 = 0) && !bit w2 i) 0 (m - 2) =
                  countRange (fun i => decide (i % 2 = 0)) 0 (m - 2) := by
                apply countRange_congr
                intro i _ hi
                by_cases hpar : i % 2 = 0
                · have hf1 := hallp i (by omega)
                  simp [hpar] at hf1
                  rw [← hdiff_other i (by omega) (by omega), hf1]
                  simp [hpar]
                · simp [hpar]
              rw [hright, countRange_even_all 0 (m - 2) (by omega) (by omega) (by omega)]
              omega
            · have hp1_eq : pStar1 w1 = lastMatch1 (fun i => decide (i % 2 = 0) && bit w1 i) (L - 1) := by
                unfold pStar1; rw [hlen1]
              rw [Bool.and_eq_true, decide_eq_true_eq] at htrp
              let p0 := pStar1 w1 - 1
              have hp0_even : p0 % 2 = 0 := by
                change (pStar1 w1 - 1) % 2 = 0; rw [hp1_eq]; exact htrp.1
              have hp0_true : bit w1 p0 = true := by
                change bit w1 (pStar1 w1 - 1) = true; rw [hp1_eq]; exact htrp.2
              have hp0_le : p0 + 2 ≤ m - 2 := by omega
              rw [countRange_split (by omega : p0 ≤ p0 + 2) hp0_le]
              have hgap0 : countRange (fun i => decide (i % 2 = 0) && !bit w2 i) p0 (p0 + 2) = 0 := by
                apply countRange_zero_of_false
                intro i h1' h2'
                by_cases hi : i = p0
                · rw [hi, ← hdiff_other p0 (by omega) (by omega), hp0_true]; simp
                · have hodd_i : ¬ (i % 2 = 0) := by omega
                  simp [hodd_i]
              have htail : countRange (fun i => decide (i % 2 = 0) && !bit w2 i) (p0 + 2) (m - 2) =
                  countRange (fun i => decide (i % 2 = 0)) (p0 + 2) (m - 2) := by
                apply countRange_congr
                intro i h1' h2'
                by_cases hpar : i % 2 = 0
                · have hf1 := hmaxp i (by omega) (by omega)
                  simp [hpar] at hf1
                  rw [← hdiff_other i (by omega) (by omega), hf1]
                  simp [hpar]
                · simp [hpar]
              rw [hgap0, htail, countRange_even_all (p0 + 2) (m - 2) hp0_le (by omega) (by omega)]
              omega
          have hstep : 1 ≤ m / 2 - (pStar1 w1 + 1) / 2 := by omega
          unfold phi; rw [ho_eq, hk_diff, hz_diff]; omega
      -- One of `w1 = delAt w m` or `w2 = delAt w e0` has `phi = 0`!
      have hlt1 := phi_lt_two w1
      have hlt2 := phi_lt_two w2
      by_cases hphi1 : phi w1 = 0
      · exact ⟨m, by omega, by omega, Or.inr ⟨heven1, hphi1⟩⟩
      · have hphi2 : phi w2 = 0 := by omega
        exact ⟨e0, by omega, by omega, Or.inr ⟨heven2, hphi2⟩⟩
  · -- `A = 1`
    have hA1 : A = 1 := by omega
    by_cases hB2 : 2 ≤ B
    · -- Subcase B1b: `A = 1, B ≥ 2` ⇒ `idx = L - 2` wins!
      let w' := delAt w (L - 2)
      have hlen' : w'.length = L - 1 := delAt_length (by omega)
      have heven' : w'.length % 2 = 0 := by omega
      have hbit' : ∀ i < L - 1, bit w' i = if i < L - 2 then bit w i else bit w (i + 1) :=
        fun i hi => bit_delAt (by omega) hi
      have hB_tail : countRange Pb (L - 2) L = 1 := by
        apply countRange_one_point (j := L - 1) (by omega) (by omega)
        · simp [Pb, show (L - 1) % 2 = 0 by omega, h1L]
        · intro i h1' h2' hne
          have hi : i = L - 2 := by omega
          rw [hi]; simp [Pb, show ¬ ((L - 2) % 2 = 0) by omega]
      have hB_body : 0 < countRange Pb (m + 1) (L - 2) := by
        rcases Nat.lt_or_ge (m + 1) (L - 2) with hlt | hge
        · have hsp := countRange_split (P := Pb) (by omega : m + 1 ≤ L - 2) (by omega : L - 2 ≤ L)
          omega
        · have hsp := countRange_split (P := Pb) (by omega : L - 2 ≤ m + 1) (by omega : m + 1 ≤ L)
          omega
      have hlm_gt : m + 1 < lastMatch1 Pb (L - 2) := lastMatch1_gt_of_countRange_pos hB_body
      rcases lastMatch1_spec Pb (L - 2) with ⟨h0', _⟩ | ⟨_, hle, htr, hmax⟩
      · omega
      · rw [Bool.and_eq_true, decide_eq_true_eq] at htr
        let jmax := lastMatch1 Pb (L - 2) - 1
        have hjmax_even : jmax % 2 = 0 := htr.1
        have hjmax_true : bit w jmax = true := htr.2
        have hq' : qStar w' = m + 1 := by
          unfold qStar; rw [hlen']
          apply firstMatch_eq_of_some (by omega)
          · rw [hbit' (m + 1) (by omega)]
            simp [show m + 1 < L - 2 by omega, show (m + 1) % 2 = 1 by omega,
              hodd_right (m + 1) (by omega) (by omega) (by omega)]
          · intro j hj
            by_cases hpar : j % 2 = 1
            · rw [hbit' j (by omega)]
              simp [show j < L - 2 by omega, hpar, hodd_left j (by omega) hpar]
            · simp [hpar]
        have hp' : pStar1 w' = jmax + 1 := by
          unfold pStar1; rw [hlen']
          apply lastMatch1_eq_some (by omega)
          · rw [hbit' jmax (by omega)]
            simp [show jmax < L - 2 by omega, hjmax_even, hjmax_true]
          · intro j hj1 hj2
            by_cases hpar : j % 2 = 0
            · have hjlt : j < L - 2 := by omega
              rw [hbit' j hj2]
              simp only [hjlt, ↓reduceIte]
              exact hmax j (by omega) hjlt
            · simp [hpar]
        have hz' : zL w' = 1 := by
          unfold zL; rw [hp', hq']
          have hmin : min (jmax + 1 - 1) (m + 1) = m + 1 := by omega
          rw [hmin]
          have hcongr : countRange (fun i => decide (i % 2 = 0) && !bit w' i) 0 (m + 1) =
              countRange Pa 0 (m + 1) := by
            apply countRange_congr
            intro i _ hi
            rw [hbit' i (by omega)]
            simp [Pa, show i < L - 2 by omega]
          rw [hcongr, countRange_succ_right (by omega : 0 ≤ m)]
          have hA1' : countRange Pa 0 m = 1 := hA1
          simp [Pa, hm_true, hA1']
        have ho' : oR w' = 1 := by
          unfold oR; rw [hp', hq', hlen']
          apply countRange_one_point (j := L - 2) (by omega) (by omega)
          · rw [hbit' (L - 2) (by omega)]
            simp [show (L - 2) % 2 = 1 by omega, show L - 2 + 1 = L - 1 by omega, h1L]
          · intro i h1' h2' hne
            have hilt : i < L - 2 := by omega
            by_cases hpar : i % 2 = 1
            · rw [hbit' i h2']
              simp [hilt, hpar, hodd_right i (by omega) (by omega) hpar]
            · simp [hpar]
        have hk' : kVal w' = 0 := by unfold kVal; rw [hq', hp']; omega
        exact ⟨L - 2, by omega, by omega, Or.inr ⟨heven', by unfold phi; rw [hz', ho', hk']⟩⟩
    · -- Subcase B1c: `A = 1, B = 1` ⇒ `idx = m` wins!
      have hB1 : B = 1 := by omega
      have hA_tail0 : countRange Pa 1 m = 0 := by
        have hsp := countRange_split (P := Pa) (by omega : 0 ≤ 1) (by omega : 1 ≤ m)
        have h0c : countRange Pa 0 1 = 1 := by
          rw [countRange_succ_right (Nat.le_refl 0), countRange_empty (Nat.le_refl 0)]
          simp [Pa, h0]
        omega
      have hB_head0 : countRange Pb (m + 1) (L - 1) = 0 := by
        have hsp := countRange_split (P := Pb) (by omega : m + 1 ≤ L - 1) (by omega : L - 1 ≤ L)
        have h1c : countRange Pb (L - 1) L = 1 := by
          apply countRange_one_point (j := L - 1) (by omega) (by omega)
          · simp [Pb, show (L - 1) % 2 = 0 by omega, h1L]
          · intro i _ _ hne; omega
        omega
      have hall_left_true : ∀ i, 0 < i → i < m → bit w i = true := by
        intro i hi1 hi2
        by_cases hpar : i % 2 = 1
        · exact hodd_left i hi2 hpar
        · have hpar0 : i % 2 = 0 := by omega
          cases hb : bit w i with
          | true => rfl
          | false =>
            have h1' : 1 ≤ countRange Pa 1 m := by
              rw [countRange_split (by omega : 1 ≤ i) (by omega : i ≤ m),
                  countRange_succ_left hi2]
              simp [Pa, hpar0, hb]; omega
            omega
      have hall_right_false : ∀ i, m < i → i < L - 1 → bit w i = false := by
        intro i hi1 hi2
        by_cases hpar : i % 2 = 1
        · exact hodd_right i hi1 (by omega) hpar
        · have hpar0 : i % 2 = 0 := by omega
          cases hb : bit w i with
          | false => rfl
          | true =>
            have h1' : 1 ≤ countRange Pb (m + 1) (L - 1) := by
              rw [countRange_split (by omega : m + 1 ≤ i) (by omega : i ≤ L - 1),
                  countRange_succ_left hi2]
              simp [Pb, hpar0, hb]; omega
            omega
      let w' := delAt w m
      have hlen' : w'.length = L - 1 := delAt_length (by omega)
      have heven' : w'.length % 2 = 0 := by omega
      have hbit' : ∀ i < L - 1, bit w' i = if i < m then bit w i else bit w (i + 1) :=
        fun i hi => bit_delAt (by omega) hi
      have hp' : pStar1 w' = if m = 2 then 0 else m - 1 := by
        unfold pStar1; rw [hlen']
        by_cases hm2 : m = 2
        · simp only [hm2, ↓reduceIte]
          apply lastMatch1_eq_zero
          intro j hj
          by_cases hpar : j % 2 = 0
          · rw [hbit' j hj]
            by_cases hj0 : j = 0
            · subst hj0; simp [hm2, h0]
            · simp only [show ¬ (j < m) by omega, ↓reduceIte]
              simp [hpar, hall_right_false (j + 1) (by omega) (by omega)]
          · simp [hpar]
        · simp only [hm2, ↓reduceIte]
          have hsub : m - 1 = (m - 2) + 1 := by omega
          rw [hsub]
          apply lastMatch1_eq_some (by omega)
          · rw [hbit' (m - 2) (by omega)]
            simp [show m - 2 < m by omega, show (m - 2) % 2 = 0 by omega,
              hall_left_true (m - 2) (by omega) (by omega)]
          · intro j hj1 hj2
            by_cases hpar : j % 2 = 0
            · rw [hbit' j hj2]
              simp only [show ¬ (j < m) by omega, ↓reduceIte]
              simp [hpar, hall_right_false (j + 1) (by omega) (by omega)]
            · simp [hpar]
      have hq' : qStar w' = if L = m + 3 then L - 1 else m + 1 := by
        unfold qStar; rw [hlen']
        by_cases hL3 : L = m + 3
        · simp only [hL3, ↓reduceIte]
          apply firstMatch_eq_of_none
          intro j hj
          by_cases hpar : j % 2 = 1
          · rw [hbit' j (by omega)]
            by_cases hjm : j < m
            · simp [hjm, hpar, hall_left_true j (by omega) hjm]
            · have hjlast : j = m + 1 := by omega
              subst hjlast
              simp only [show ¬ (m + 1 < m) by omega, ↓reduceIte]
              have hidx : m + 1 + 1 = L - 1 := by omega
              rw [hidx, h1L]; simp
          · simp [hpar]
        · simp only [hL3, ↓reduceIte]
          apply firstMatch_eq_of_some (by omega)
          · rw [hbit' (m + 1) (by omega)]
            simp only [show ¬ (m + 1 < m) by omega, ↓reduceIte]
            simp [show (m + 1) % 2 = 1 by omega, hall_right_false (m + 2) (by omega) (by omega)]
          · intro j hj
            by_cases hpar : j % 2 = 1
            · rw [hbit' j (by omega)]
              simp [show j < m by omega, hpar, hall_left_true j (by omega) (by omega)]
            · simp [hpar]
      have hz' : zL w' = if m = 2 then 0 else 1 := by
        unfold zL; rw [hp', hq']
        by_cases hm2 : m = 2
        · simp only [hm2, ↓reduceIte]
          exact countRange_empty (by omega)
        · simp only [hm2, ↓reduceIte]
          have hmin : min (m - 1 - 1) (if L = m + 3 then L - 1 else m + 1) = m - 2 := by
            split <;> omega
          rw [hmin]
          apply countRange_one_point (j := 0) (by omega) (by omega)
          · rw [hbit' 0 (by omega)]; simp [show 0 < m by omega, h0]
          · intro i h1' h2' hne
            rw [hbit' i (by omega)]
            simp [show i < m by omega, hall_left_true i (by omega) (by omega)]
      have ho' : oR w' = if L = m + 3 then 0 else 1 := by
        unfold oR; rw [hp', hq', hlen']
        by_cases hL3 : L = m + 3
        · simp only [hL3, ↓reduceIte]
          exact countRange_empty (by omega)
        · simp only [hL3, ↓reduceIte]
          have hmax_eq : max (if m = 2 then 0 else m - 1) (m + 1 + 1) = m + 2 := by
            split <;> omega
          rw [hmax_eq]
          apply countRange_one_point (j := L - 2) (by omega) (by omega)
          · rw [hbit' (L - 2) (by omega)]
            simp only [show ¬ (L - 2 < m) by omega, ↓reduceIte]
            simp [show (L - 2) % 2 = 1 by omega, show L - 2 + 1 = L - 1 by omega, h1L]
          · intro i h1' h2' hne
            rw [hbit' i h2']
            simp only [show ¬ (i < m) by omega, ↓reduceIte]
            simp [hall_right_false (i + 1) (by omega) (by omega)]
      have hphi0 : phi w' = 0 := by
        unfold phi kVal; rw [hz', ho', hp', hq']
        by_cases hL3 : L = m + 3 <;> by_cases hm2 : m = 2
        · simp only [hL3, ↓reduceIte]; simp only [hm2, ↓reduceIte]
        · simp only [hL3, ↓reduceIte]; simp only [hm2, ↓reduceIte]; omega
        · simp only [hL3, ↓reduceIte]; simp only [hm2, ↓reduceIte]
        · simp only [hL3, ↓reduceIte]; simp only [hm2, ↓reduceIte]; omega
      exact ⟨m, by omega, by omega, Or.inr ⟨heven', hphi0⟩⟩

theorem isPStar_odd_complete {w : List Bool} (hlen : 2 ≤ w.length) (hodd : w.length % 2 = 1)
    (h0 : bit w 0 = false) (h1 : bit w (w.length - 1) = true) :
    ∃ w', WordMove w w' ∧ IsPStar w' := by
  have hwne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  by_cases ht_nil : delTopRow w = []
  · exact ⟨[], ⟨hwne, Or.inl ht_nil.symm⟩, Or.inl rfl⟩
  · by_cases hl_nil : delLeftCol w = []
    · exact ⟨[], ⟨hwne, Or.inr (Or.inl hl_nil.symm)⟩, Or.inl rfl⟩
    · -- Neither top-row nor left-col gives `[]`: so there is an interior `true` AND an interior `false`!
      have hex_true : ∃ j, 0 < j ∧ j < w.length - 1 ∧ bit w j = true := by
        rcases delTopRow_spec hlen with ⟨hnil, _⟩ | ⟨L', hL'pos, hL'le, _, htr, _⟩
        · exact absurd hnil ht_nil
        · have hpos : 0 < L' - 1 := by
            rcases Nat.lt_or_ge 0 (L' - 1) with h | hle
            · exact h
            · have hz : L' - 1 = 0 := by omega
              rw [hz, h0] at htr; cases htr
          exact ⟨L' - 1, hpos, by omega, htr⟩
      have hex_false : ∃ j, 0 < j ∧ j < w.length - 1 ∧ bit w j = false := by
        have hcw_len : (conjWord w).length = w.length := conjWord_length w
        rcases delTopRow_spec (w := conjWord w) (by omega) with
          ⟨hnil, _⟩ | ⟨L', hL'pos, hL'le, _, htr, _⟩
        · rw [← conjWord_delLeftCol] at hnil
          have : (conjWord (delLeftCol w)).length = 0 := by rw [hnil]; rfl
          rw [conjWord_length] at this
          exact absurd (List.eq_nil_of_length_eq_zero this) hl_nil
        · rw [bit_conjWord (by omega)] at htr
          have hne0 : L' - 1 ≠ 0 := by
            intro hz
            rw [hz, Nat.sub_zero, h1] at htr; cases htr
          have hf : bit w (w.length - 1 - (L' - 1)) = false := by
            cases hb : bit w (w.length - 1 - (L' - 1)) <;> simp_all
          exact ⟨w.length - 1 - (L' - 1), by omega, by omega, hf⟩
      -- Hence `w.length ≥ 5`
      have hlen5 : 5 ≤ w.length := by
        rcases hex_true with ⟨j1, h1a, h1b, ht1⟩
        rcases hex_false with ⟨j2, h2a, h2b, hf2⟩
        have hne : j1 ≠ j2 := by intro h; rw [h, hf2] at ht1; cases ht1
        omega
      let L := w.length
      have h1L : bit w (L - 1) = true := h1
      let Qp : Nat → Bool := fun i => decide (i % 2 = 1) && !bit w i
      let Pp : Nat → Bool := fun i => decide (i % 2 = 1) && bit w i
      rcases lastMatch1_spec Pp L with ⟨hp0, hall_odd_false⟩ | ⟨hp_pos, hp_le, hp_tr, hp_max⟩
      · -- Case B0: all odd indices `< L` are `false`
        have hall_f : ∀ i < L, i % 2 = 1 → bit w i = false := by
          intro i hi hpar
          have := hall_odd_false i hi
          simp [Pp, hpar] at this; exact this
        exact ⟨delAt w (L - 2), ⟨hwne, Or.inr (Or.inr ⟨L - 2, by omega, by omega, rfl⟩)⟩,
          odd_case_B0 hlen5 hodd h0 h1 hall_f hex_true⟩
      · rcases firstMatch_spec Qp L with ⟨hqL, hall_odd_true⟩ | ⟨hq_lt, hq_tr, hq_min⟩
        · -- Case B0': all odd indices `< L` are `true` → apply `odd_case_B0` to `conjWord w`!
          have hcw_len : (conjWord w).length = L := conjWord_length w
          have hcw_valid := conjWord_valid (Or.inr ⟨hlen, h0, h1⟩)
          rcases hcw_valid with hnil | ⟨_, h0c, h1c⟩
          · rw [hnil] at hcw_len; simp at hcw_len; omega
          · have hall_fc : ∀ i < (conjWord w).length, i % 2 = 1 → bit (conjWord w) i = false := by
              intro i hi hpar
              rw [bit_conjWord (by omega)]
              have hpar' : (L - 1 - i) % 2 = 1 := by omega
              have ht := hall_odd_true (L - 1 - i) (by omega)
              simp [Qp, hpar'] at ht
              rw [ht]; rfl
            have hex_tc : ∃ j, 0 < j ∧ j < (conjWord w).length - 1 ∧ bit (conjWord w) j = true := by
              rcases hex_false with ⟨j, hj1, hj2, hfj⟩
              refine ⟨L - 1 - j, by omega, by omega, ?_⟩
              rw [bit_conjWord (by omega)]
              have hidx : L - 1 - (L - 1 - j) = j := by omega
              rw [hidx, hfj]; rfl
            have hres := odd_case_B0 (by omega) (by omega) h0c h1c hall_fc hex_tc
            have hidx : L - 1 - 1 = (conjWord w).length - 2 := by omega
            have hcw_del : conjWord (delAt w 1) = delAt (conjWord w) ((conjWord w).length - 2) := by
              rw [conjWord_delAt (by omega), hidx]
            rw [← hcw_del, isPStar_conjWord] at hres
            exact ⟨delAt w 1, ⟨hwne, Or.inr (Or.inr ⟨1, by omega, by omega, rfl⟩)⟩, hres⟩
        · -- Both `qL < L` and `pR = lastMatch1 Pp L - 1 < L` exist!
          rw [Bool.and_eq_true, decide_eq_true_eq] at hp_tr hq_tr
          let qL := firstMatch Qp L
          let pR := lastMatch1 Pp L - 1
          have hqL_odd : qL % 2 = 1 := hq_tr.1
          have hqL_false : bit w qL = false := by
            have h := hq_tr.2; change !bit w qL = true at h
            cases hb : bit w qL <;> simp_all
          have hpR_odd : pR % 2 = 1 := hp_tr.1
          have hpR_true : bit w pR = true := hp_tr.2
          have hqL_min' : ∀ j < qL, j % 2 = 1 → bit w j = true := by
            intro j hj hpar
            have := hq_min j hj
            simp [Qp, hpar] at this; exact this
          have hpR_max' : ∀ j, pR < j → j < L → j % 2 = 1 → bit w j = false := by
            intro j hj1 hj2 hpar
            have := hp_max j (by omega) hj2
            simp [Pp, hpar] at this; exact this
          have hne_qp : qL ≠ pR := by
            intro heq; rw [heq, hpR_true] at hqL_false; cases hqL_false
          by_cases hA_case : qL < pR
          · -- Case A: `qL < pR`
            let A := countRange (fun i => decide (i % 2 = 0) && !bit w i) 0 qL
            let B := countRange (fun i => decide (i % 2 = 0) && bit w i) (pR + 1) L
            have hA_ge1 : 1 ≤ A := by
              have hsp := countRange_split (P := fun i => decide (i % 2 = 0) && !bit w i)
                (by omega : 0 ≤ 1) (by omega : 1 ≤ qL)
              have h0c : countRange (fun i => decide (i % 2 = 0) && !bit w i) 0 1 = 1 := by
                rw [countRange_succ_right (Nat.le_refl 0), countRange_empty (Nat.le_refl 0)]
                simp [h0]
              omega
            have hB_ge1 : 1 ≤ B := by
              have hsp := countRange_split (P := fun i => decide (i % 2 = 0) && bit w i)
                (by omega : pR + 1 ≤ L - 1) (by omega : L - 1 ≤ L)
              have h1c : countRange (fun i => decide (i % 2 = 0) && bit w i) (L - 1) L = 1 := by
                apply countRange_one_point (j := L - 1) (by omega) (by omega)
                · simp [show (L - 1) % 2 = 0 by omega, h1L]
                · intro i _ _ hne; omega
              omega
            by_cases hAB_even : (A + B) % 2 = 0
            · -- Subcase A1: `idx = qL + 1` wins!
              let w' := delAt w (qL + 1)
              have hlen' : w'.length = L - 1 := delAt_length (by omega)
              have heven' : w'.length % 2 = 0 := by omega
              have hbit' : ∀ i < L - 1, bit w' i = if i < qL + 1 then bit w i else bit w (i + 1) :=
                fun i hi => bit_delAt (by omega) hi
              have hq' : qStar w' = qL := by
                unfold qStar; rw [hlen']
                apply firstMatch_eq_of_some (by omega)
                · rw [hbit' qL (by omega)]
                  simp [show qL < qL + 1 by omega, hqL_odd, hqL_false]
                · intro j hj
                  by_cases hpar : j % 2 = 1
                  · rw [hbit' j (by omega)]
                    simp [show j < qL + 1 by omega, hpar, hqL_min' j hj hpar]
                  · simp [hpar]
              have hp' : pStar1 w' = pR := by
                unfold pStar1; rw [hlen']
                have hsub : pR = (pR - 1) + 1 := by omega
                rw [hsub]
                apply lastMatch1_eq_some (by omega)
                · rw [hbit' (pR - 1) (by omega)]
                  simp only [show ¬ (pR - 1 < qL + 1) by omega, ↓reduceIte]
                  simp [show (pR - 1) % 2 = 0 by omega, show pR - 1 + 1 = pR by omega, hpR_true]
                · intro j hj1 hj2
                  by_cases hpar : j % 2 = 0
                  · rw [hbit' j hj2]
                    simp only [show ¬ (j < qL + 1) by omega, ↓reduceIte]
                    simp [hpar, hpR_max' (j + 1) (by omega) (by omega) (by omega)]
                  · simp [hpar]
              have hz' : zL w' = A := by
                unfold zL; rw [hp', hq']
                have hmin : min (pR - 1) qL = qL := by omega
                rw [hmin]
                apply countRange_congr
                intro i _ hi
                rw [hbit' i (by omega)]; simp [show i < qL + 1 by omega]
              have ho' : oR w' = B := by
                unfold oR; rw [hp', hq', hlen']
                have hmax_eq : max pR (qL + 1) = pR := by omega
                rw [hmax_eq]
                have hcongr : countRange (fun i => decide (i % 2 = 1) && bit w' i) pR (L - 1) =
                    countRange (fun i => decide ((i + 1) % 2 = 0) && bit w (i + 1)) pR (L - 1) := by
                  apply countRange_congr
                  intro i h1' h2'
                  rw [hbit' i h2']
                  simp only [show ¬ (i < qL + 1) by omega, ↓reduceIte]
                  have hpar : (i % 2 = 1) ↔ ((i + 1) % 2 = 0) := by omega
                  by_cases hp : i % 2 = 1
                  · simp [hp, hpar.mp hp]
                  · have hn : ¬ ((i + 1) % 2 = 0) := fun h => hp (hpar.mpr h)
                    simp [hp, hn]
                rw [hcongr, countRange_shift (fun j => decide (j % 2 = 0) && bit w j) pR (L - 1) 1]
                have hL1 : L - 1 + 1 = L := by omega
                rw [hL1]
              have hk' : kVal w' = 0 := by unfold kVal; rw [hq', hp']; omega
              exact ⟨delAt w (qL + 1), ⟨hwne, Or.inr (Or.inr ⟨qL + 1, by omega, by omega, rfl⟩)⟩,
                Or.inr ⟨heven', by unfold phi; rw [hz', ho', hk']; omega⟩⟩
            · -- `(A + B) % 2 = 1`: either `B` is even (`≥ 2`) or `A` is even (`≥ 2`)
              by_cases hB_even : B % 2 = 0
              · have hA_odd : countRange (fun i => decide (i % 2 = 0) && !bit w i) 0 qL % 2 = 1 := by
                  change A % 2 = 1; omega
                have hB_ge2 : 2 ≤ countRange (fun i => decide (i % 2 = 0) && bit w i) (pR + 1) w.length := by
                  change 2 ≤ B; omega
                exact ⟨delAt w (L - 2), ⟨hwne, Or.inr (Or.inr ⟨L - 2, by omega, by omega, rfl⟩)⟩,
                  odd_case_A_right hlen5 hodd h1 hqL_odd hpR_odd hA_case (by omega)
                    hqL_false hqL_min' hpR_max' hA_odd hB_ge2⟩
              · -- `A % 2 = 0` (`A ≥ 2`), `B % 2 = 1` → apply `odd_case_A_right` to `conjWord w`!
                have hcw_len : (conjWord w).length = L := conjWord_length w
                have hcw_valid := conjWord_valid (Or.inr ⟨hlen, h0, h1⟩)
                rcases hcw_valid with hnil | ⟨_, _, h1c⟩
                · rw [hnil] at hcw_len; simp at hcw_len; omega
                · let qL' := L - 1 - pR
                  let pR' := L - 1 - qL
                  have hqL'_false : bit (conjWord w) qL' = false := by
                    rw [bit_conjWord (by omega)]
                    have hidx : L - 1 - qL' = pR := by omega
                    rw [hidx, hpR_true]; rfl
                  have hqL'_min : ∀ j < qL', j % 2 = 1 → bit (conjWord w) j = true := by
                    intro j hj hpar
                    rw [bit_conjWord (by omega)]
                    rw [hpR_max' (L - 1 - j) (by omega) (by omega) (by omega)]; rfl
                  have hpR'_max : ∀ j, pR' < j → j < (conjWord w).length → j % 2 = 1 →
                      bit (conjWord w) j = false := by
                    intro j hj1 hj2 hpar
                    rw [bit_conjWord (by omega)]
                    rw [hqL_min' (L - 1 - j) (by omega) (by omega)]; rfl
                  have hA'_eq : countRange (fun i => decide (i % 2 = 0) && !bit (conjWord w) i) 0 qL' = B := by
                    have hcongr : countRange (fun i => decide (i % 2 = 0) && !bit (conjWord w) i) 0 qL' =
                        countRange (fun i => decide ((L - 1 - i) % 2 = 0) && bit w (L - 1 - i)) 0 qL' := by
                      apply countRange_congr
                      intro i _ hi
                      rw [bit_conjWord (by omega), Bool.not_not]
                      have hpar : (i % 2 = 0) ↔ ((L - 1 - i) % 2 = 0) := by omega
                      by_cases hp : i % 2 = 0
                      · simp [hp, hpar.mp hp, L]
                      · have hn : ¬ ((L - 1 - i) % 2 = 0) := fun h => hp (hpar.mpr h)
                        simp [hp, hn]
                    rw [hcongr, countRange_reverse (fun j => decide (j % 2 = 0) && bit w j) L 0 qL'
                      (Nat.zero_le _) (by omega), Nat.sub_zero]
                    have hsub : L - qL' = pR + 1 := by omega
                    rw [hsub]
                  have hB'_eq : countRange (fun i => decide (i % 2 = 0) && bit (conjWord w) i)
                      (pR' + 1) (conjWord w).length = A := by
                    rw [hcw_len]
                    have hcongr : countRange (fun i => decide (i % 2 = 0) && bit (conjWord w) i) (pR' + 1) L =
                        countRange (fun i => decide ((L - 1 - i) % 2 = 0) && !bit w (L - 1 - i)) (pR' + 1) L := by
                      apply countRange_congr
                      intro i h1' h2'
                      rw [bit_conjWord h2']
                      have hpar : (i % 2 = 0) ↔ ((L - 1 - i) % 2 = 0) := by omega
                      by_cases hp : i % 2 = 0
                      · simp [hp, hpar.mp hp, L]
                      · have hn : ¬ ((L - 1 - i) % 2 = 0) := fun h => hp (hpar.mpr h)
                        simp [hp, hn]
                    rw [hcongr, countRange_reverse (fun j => decide (j % 2 = 0) && !bit w j) L (pR' + 1) L
                      (by omega) (Nat.le_refl L), Nat.sub_self]
                    have hsub : L - (pR' + 1) = qL := by omega
                    rw [hsub]
                  have hres := odd_case_A_right (w := conjWord w) (by omega) (by omega) h1c
                    (qL := qL') (pR := pR') (by omega) (by omega) (by omega) (by omega)
                    hqL'_false hqL'_min hpR'_max (by omega) (by omega)
                  have hidx : L - 1 - 1 = (conjWord w).length - 2 := by omega
                  have hcw_del : conjWord (delAt w 1) = delAt (conjWord w) ((conjWord w).length - 2) := by
                    rw [conjWord_delAt (by omega), hidx]
                  rw [← hcw_del, isPStar_conjWord] at hres
                  exact ⟨delAt w 1, ⟨hwne, Or.inr (Or.inr ⟨1, by omega, by omega, rfl⟩)⟩, hres⟩
          · -- Case B1: `pR < qL`, forcing `qL = pR + 2`!
            have hq_eq_p2 : qL = pR + 2 := by
              rcases Nat.lt_or_ge (pR + 2) qL with hlt | hge
              · have ht := hqL_min' (pR + 2) hlt (by omega)
                have hf := hpR_max' (pR + 2) (by omega) (by omega) (by omega)
                rw [ht] at hf; cases hf
              · omega
            let m := pR + 1
            have hm_even : m % 2 = 0 := by omega
            have hm_lo : 2 ≤ m := by omega
            have hm_hi : m ≤ L - 3 := by omega
            have hodd_left : ∀ j < m, j % 2 = 1 → bit w j = true :=
              fun j hj hpar => hqL_min' j (by omega) hpar
            have hodd_right : ∀ j, m < j → j < L → j % 2 = 1 → bit w j = false :=
              fun j hj1 hj2 hpar => hpR_max' j (by omega) hj2 hpar
            cases hbm : bit w m with
            | true =>
              rcases odd_case_B1_true hlen5 hodd h0 h1 hm_even hm_lo hm_hi hbm hodd_left hodd_right with
                ⟨idx, hidx1, hidx2, hps⟩
              exact ⟨delAt w idx, ⟨hwne, Or.inr (Or.inr ⟨idx, hidx1, hidx2, rfl⟩)⟩, hps⟩
            | false =>
              -- Mirror symmetry: `bit (conjWord w) (L - 1 - m) = true`!
              have hcw_len : (conjWord w).length = L := conjWord_length w
              have hcw_valid := conjWord_valid (Or.inr ⟨hlen, h0, h1⟩)
              rcases hcw_valid with hnil | ⟨_, h0c, h1c⟩
              · rw [hnil] at hcw_len; simp at hcw_len; omega
              · let m' := L - 1 - m
                have hbm' : bit (conjWord w) m' = true := by
                  rw [bit_conjWord (by omega)]
                  have hidx : L - 1 - m' = m := by omega
                  rw [hidx, hbm]; rfl
                have hodd_left' : ∀ j < m', j % 2 = 1 → bit (conjWord w) j = true := by
                  intro j hj hpar
                  rw [bit_conjWord (by omega)]
                  rw [hodd_right (L - 1 - j) (by omega) (by omega) (by omega)]; rfl
                have hodd_right' : ∀ j, m' < j → j < (conjWord w).length → j % 2 = 1 →
                    bit (conjWord w) j = false := by
                  intro j hj1 hj2 hpar
                  rw [bit_conjWord (by omega)]
                  rw [hodd_left (L - 1 - j) (by omega) (by omega)]; rfl
                rcases odd_case_B1_true (w := conjWord w) (by omega) (by omega) h0c h1c
                  (m := m') (by omega) (by omega) (by omega) hbm' hodd_left' hodd_right' with
                  ⟨idx', hidx1', hidx2', hps'⟩
                let idx := L - 1 - idx'
                have hcw_del : conjWord (delAt w idx) = delAt (conjWord w) idx' := by
                  rw [conjWord_delAt (by omega)]
                  have hsub : L - 1 - idx = idx' := by omega
                  rw [hsub]
                rw [← hcw_del, isPStar_conjWord] at hps'
                exact ⟨delAt w idx, ⟨hwne, Or.inr (Or.inr ⟨idx, by omega, by omega, rfl⟩)⟩, hps'⟩

theorem isPStar_word_complete {w : List Bool} (hv : ValidWord w) (hnp : ¬ IsPStar w) :
    ∃ w', WordMove w w' ∧ IsPStar w' := by
  rcases hv with rfl | ⟨hlen, h0, h1⟩
  · exact absurd (Or.inl rfl) hnp
  · by_cases heven : w.length % 2 = 0
    · have hphi1 : phi w = 1 := by
        have hlt2 := phi_lt_two w
        have hne0 : phi w ≠ 0 := fun hz => hnp (Or.inr ⟨heven, hz⟩)
        omega
      exact isPStar_even_complete hlen heven h0 h1 hphi1
    · exact isPStar_odd_complete hlen (by omega) h0 h1

/-! ## Part 6: Main Theorems — Exact CRIM Characterization & Even-Rank Conjecture -/

/-- Exact closed-form `O(r + λ₁)` characterization of all CRIM `P`-positions and `N`-positions. -/
theorem crim_iff_isPStar (m : Position) (hm : ValidPos m) :
    (IsPPosition m ↔ IsPStar (toWord m)) ∧ (IsNPosition m ↔ ¬ IsPStar (toWord m)) := by
  refine crim_characterization_of_invariant (fun p => IsPStar (toWord p)) ?_ ?_ m hm
  · intro p hp hps q hmove
    exact isPStar_stable (toWord_valid hp) hps (isMove_to_wordMove hp hmove)
  · intro p hp hnp
    rcases isPStar_word_complete (toWord_valid hp) hnp with ⟨w', hwm, hps'⟩
    rcases wordMove_to_isMove hp hwm with ⟨q, hmove, hq⟩
    exact ⟨q, hmove, hq.symm ▸ hps'⟩

theorem crim_p_position_iff_isPStar (m : Position) (hm : ValidPos m) :
    IsPPosition m ↔ IsPStar (toWord m) :=
  (crim_iff_isPStar m hm).1

theorem crim_n_position_iff_not_isPStar (m : Position) (hm : ValidPos m) :
    IsNPosition m ↔ ¬ IsPStar (toWord m) :=
  (crim_iff_isPStar m hm).2

/-- **Conjecture 1 of Bašić, Gottlieb, and Krnc (`arXiv:2606.16828`):**
Every `P`-position of CRIM has even Dyson rank `|r - λ₁|`. -/
theorem crim_p_position_even_rank (m : Position) (hm : ValidPos m) (hp : IsPPosition m) :
    Even (rank m) := by
  have hps : IsPStar (toWord m) := (crim_p_position_iff_isPStar m hm).mp hp
  rw [even_rank_iff_even_toWord_length hm]
  rcases hps with hnil | ⟨heven, _⟩
  · rw [hnil]; rfl
  · exact heven

end CrimEvenRank

#print axioms CrimEvenRank.crim_iff_isPStar
#print axioms CrimEvenRank.crim_p_position_iff_isPStar
#print axioms CrimEvenRank.crim_n_position_iff_not_isPStar
#print axioms CrimEvenRank.crim_p_position_even_rank
