module

public import AlmostTree.Formula

@[expose] public section

/-!
# Graphs with a feedback vertex set of `⌊√n⌋` vertices

Hardness. With `t = c²N²q + 2N` copies of every clause (`sqrtCopies c N q`), the formula graph has
`n = 2N + qt` vertices (`card_fvertex`), its `2N` literal vertices number at most `⌊√n⌋` when
`c ≥ 1` and `q ≥ 2` (`litSet_le_sqrt`), and `c√n · N < t` (`sqrt_gap`, `sqrt_bound_lt`). Hence a set
within `c√n` of every independent dominating set has fewer than `t` vertices exactly when the formula
is satisfiable (`sqrt_decides`).

Siriaisa. If `S` is no larger than the output of `c0` for a modulator of at most `s ≥ 2` vertices,
and `S` has at most one vertex whenever the graph has an independent dominating set of at most one
vertex (the greedy strategy `c3` of Siriaisa), then `|S| ≤ s · |C|` for every independent dominating
set `C` (`c0_sqrt_ratio`).
-/

namespace AlmostTree

open Finset

section Ratio

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- If the empty set dominates, there are no vertices, so every set is empty. -/
theorem card_eq_zero_of_dominating_empty {G : SimpleGraph V} {C S : Finset V}
    (hC : IsDominating G C) (h0 : C.card = 0) : S.card = 0 := by
  rw [card_eq_zero] at h0 ⊢
  subst h0
  rw [eq_empty_iff_forall_notMem]
  intro v _
  rcases hC v with h | ⟨u, hu, _⟩
  · simp at h
  · simp at hu

/-- Siriaisa with a modulator of at most `s ≥ 2` vertices: ratio at most `s`. -/
theorem c0_sqrt_ratio (G : SimpleGraph V) (X I D M T S C : Finset V) (s : ℕ)
    (h : IsC0Output G X I D M T) (hle : S.card ≤ T.card)
    (hone : (∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)
    (hX : X.card ≤ s) (hs : 2 ≤ s) (hC : IsIDS G C) : S.card ≤ s * C.card := by
  have hT := c0_additive G X I D M T C h hC
  rcases Nat.lt_or_ge C.card 1 with hc0 | hc1
  · rw [card_eq_zero_of_dominating_empty (S := S) hC.2 (by omega)]
    exact Nat.zero_le _
  rcases Nat.lt_or_ge C.card 2 with hc | hc
  · have h1 := hone ⟨C, hC, by omega⟩
    nlinarith
  · nlinarith

/-- Guided Siriaisa with a modulator of at most `s ≥ 2` vertices: ratio at most `s` as soon as the
part `D* ∩ X` of a minimum independent dominating set `D*` is among the guided choices. -/
theorem guided_sqrt_ratio (G : SimpleGraph V) (X T S Dopt C : Finset V) (Is : List (Finset V))
    (s : ℕ) (h : IsGuidedOutput G X Is T) (hle : S.card ≤ T.card)
    (hone : (∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)
    (hX : X.card ≤ s) (hs : 2 ≤ s) (hopt : IsIDS G Dopt)
    (hmin : ∀ C', IsIDS G C' → Dopt.card ≤ C'.card) (hmem : Dopt ∩ X ∈ Is) (hC : IsIDS G C) :
    S.card ≤ s * C.card := by
  have hT := guided_additive G X Is T Dopt h hopt hmem
  have hDC := hmin C hC
  rcases Nat.lt_or_ge C.card 1 with hc0 | hc1
  · rw [card_eq_zero_of_dominating_empty (S := S) hC.2 (by omega)]
    exact Nat.zero_le _
  rcases Nat.lt_or_ge Dopt.card 2 with hd | hd
  · have h1 := hone ⟨Dopt, hopt, by omega⟩
    nlinarith
  · nlinarith

end Ratio

section Hard

/-- The number of vertices of the formula graph. -/
theorem card_fvertex (N q t : ℕ) : Fintype.card (FVertex N q t) = 2 * N + q * t := by
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

/-- The number of clause copies of the `c√n` reduction. -/
def sqrtCopies (c N q : ℕ) : ℕ := c * c * N * N * q + 2 * N

/-- `c²N² n < t²` for `n = 2N + qt`. -/
theorem sqrt_gap (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    c * c * (N * N) * (2 * N + q * sqrtCopies c N q) < sqrtCopies c N q * sqrtCopies c N q := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have key : sqrtCopies c N (q' + 1) * sqrtCopies c N (q' + 1) =
      c * c * (N * N) * (2 * N + (q' + 1) * sqrtCopies c N (q' + 1)) +
        2 * c * c * N * N * N * q' + 4 * N * N := by
    unfold sqrtCopies
    ring
  rw [key]
  have hpos : 0 < 4 * N * N := Nat.mul_pos (Nat.mul_pos (by norm_num) hN) hN
  omega

/-- `c √n N < t`. -/
theorem sqrt_bound_lt (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    (c : ℝ) * Real.sqrt ((2 * N + q * sqrtCopies c N q : ℕ) : ℝ) * N < (sqrtCopies c N q : ℝ) := by
  have h := sqrt_gap c N q hq hN
  have hR : ((c : ℝ) * Real.sqrt ((2 * N + q * sqrtCopies c N q : ℕ) : ℝ) * N) ^ 2 <
      (sqrtCopies c N q : ℝ) ^ 2 := by
    have e : ((c : ℝ) * Real.sqrt ((2 * N + q * sqrtCopies c N q : ℕ) : ℝ) * N) ^ 2 =
        ((c * c * (N * N) * (2 * N + q * sqrtCopies c N q) : ℕ) : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [e, sq]
    exact_mod_cast h
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hR

/-- The `2N` literal vertices number at most `⌊√n⌋`. -/
theorem litSet_le_sqrt (c N q : ℕ) (hc : 1 ≤ c) (hq : 2 ≤ q) :
    (litSet N q (sqrtCopies c N q)).card ≤
      Nat.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) := by
  rw [card_litSet, card_fvertex, Nat.le_sqrt]
  unfold sqrtCopies
  have h1 : 1 ≤ c * c := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 4 ≤ q * q := by nlinarith
  have h3 : 4 * (N * N) ≤ (c * c) * (q * q) * (N * N) :=
    Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

/-- A set within `c√n` of every independent dominating set of the formula graph with
`sqrtCopies c N q` copies decides satisfiability. -/
theorem sqrt_decides (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (cl : Fin q → Finset (Lit N))
    {S : Finset (FVertex N q (sqrtCopies c N q))}
    (hS : IsIDS (formulaGraph cl (sqrtCopies c N q)) S)
    (hbound : ∀ C : Finset (FVertex N q (sqrtCopies c N q)),
      IsIDS (formulaGraph cl (sqrtCopies c N q)) C →
      (S.card : ℝ) ≤ c * Real.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) * C.card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < sqrtCopies c N q := by
  have ht : 0 < sqrtCopies c N q := by unfold sqrtCopies; omega
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := hbound _ (assign_isIDS cl τ hτ)
    rw [card_assignSet, card_fvertex] at h1
    have h2 := sqrt_bound_lt c N q hq hN
    have : (S.card : ℝ) < sqrtCopies c N q := lt_of_le_of_lt h1 h2
    exact_mod_cast this
  · intro hlt
    exact ⟨_, decode_of_card_lt cl ht hS hlt⟩

end Hard

end AlmostTree
