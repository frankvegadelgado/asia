module

public import Mathlib

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# Canonical standalone challenge

This file intentionally imports only Mathlib so Palomar can compile it in an
isolated canonical environment. The implementation lives in the project
modules imported by `Solution.lean`.
-/

/-!
# Independent dominating sets and a modulator

`IsIndependent G S`: no two vertices of `S` are adjacent in the simple graph `G`.
`IsDominating G S`: every vertex of `G` lies in `S` or has a neighbour in `S`.
`IsIDS G S`: `S` is an independent dominating set of `G` (a maximal independent set).
`ForestOutside G X`: `G - X` is a forest (`X` is a feedback vertex set).
`Free G X I v`: `v` lies outside `X` and has no neighbour in `I`, that is, `v` is a vertex of `G - X`
that the independent set `I ⊆ X` does not dominate.
-/

namespace AlmostTree

variable {V : Type*}

/-- No two vertices of `S` are adjacent. -/
def IsIndependent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- Every vertex lies in `S` or has a neighbour in `S`. -/
def IsDominating (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- `S` is an independent dominating set of `G`. -/
def IsIDS (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsIndependent G S ∧ IsDominating G S

/-- `G - X` is a forest. -/
def ForestOutside (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce {v | v ∉ X}).IsAcyclic

/-- `v` is outside `X` and has no neighbour in `I`. -/
def Free (G : SimpleGraph V) (X I : Finset V) (v : V) : Prop :=
  v ∉ X ∧ ∀ x ∈ I, ¬ G.Adj x v

end AlmostTree

/-!
# Guessing the part of the solution inside the modulator

Let `X` be a set of vertices (a feedback vertex set when `G - X` is a forest). A minimum independent
dominating set `C` of `G` meets `X` in an independent set `I = C ∩ X`, and `C \ X` is an independent
dominating set of the part of `G - X` that `I` does not dominate (the vertices `Free G X I`), so
the minimum `D` of that part satisfies `|I| + |D| ≤ |C|` (`lower_bound`). The vertices of `X` that
`I ∪ D` leaves undominated (`Pending`) are completed by a maximal independent set `M` of them, and
`I ∪ D ∪ M` is an independent dominating set of `G` (`choice_isIDS`) with at most `|C| + |X|` vertices
when `I = C ∩ X` (`choice_card_le`).

The solution of the forest part is any minimum `ForestSol`; on a forest it is what the tree dynamic
program computes.
-/

namespace AlmostTree

open Finset

variable {V : Type*} [DecidableEq V]

/-- `D` is a solution for the forest part: it avoids `X` and the neighbours of `I`, is independent,
and dominates every `Free` vertex. -/
def ForestSol (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  (∀ v ∈ D, Free G X I v) ∧ IsIndependent G D ∧
    ∀ v, Free G X I v → v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- `D` is a minimum solution for the forest part. -/
def IsMinForestSol (G : SimpleGraph V) (X I D : Finset V) : Prop :=
  ForestSol G X I D ∧ ∀ D' : Finset V, ForestSol G X I D' → D.card ≤ D'.card

/-- A vertex of `X` that `I ∪ D` does not dominate. -/
def Pending (G : SimpleGraph V) (X I D : Finset V) (x : V) : Prop :=
  x ∈ X ∧ x ∉ I ∧ ∀ y ∈ I ∪ D, ¬ G.Adj y x

/-- `M` is a maximal independent set of the pending vertices. -/
def IsCompletion (G : SimpleGraph V) (X I D M : Finset V) : Prop :=
  (∀ x ∈ M, Pending G X I D x) ∧ IsIndependent G M ∧
    ∀ x, Pending G X I D x → x ∈ M ∨ ∃ m ∈ M, G.Adj m x

/-- The choice made by the certified candidate for the independent set `I ⊆ X`. -/
def IsChoice (G : SimpleGraph V) (X I D M : Finset V) : Prop :=
  IsIndependent G I ∧ I ⊆ X ∧ IsMinForestSol G X I D ∧ IsCompletion G X I D M

/-- `I ∪ D ∪ M` is an independent dominating set of `G`. -/
theorem choice_isIDS (G : SimpleGraph V) (X I D M : Finset V) (hI : IsIndependent G I)
    (hD : ForestSol G X I D) (hM : IsCompletion G X I D M) : IsIDS G (I ∪ D ∪ M) := by
  obtain ⟨hDfree, hDind, hDdom⟩ := hD
  obtain ⟨hMpend, hMind, hMdom⟩ := hM
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [mem_union] at hu hv
    rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
    · exact hI u hu v hv huv
    · exact (hDfree v hv).2 u hu huv
    · exact (hMpend v hv).2.2 u (mem_union_left _ hu) huv
    · exact (hDfree u hu).2 v hv huv.symm
    · exact hDind u hu v hv huv
    · exact (hMpend v hv).2.2 u (mem_union_right _ hu) huv
    · exact (hMpend u hu).2.2 v (mem_union_left _ hv) huv.symm
    · exact (hMpend u hu).2.2 v (mem_union_right _ hv) huv.symm
    · exact hMind u hu v hv huv
  · intro v
    by_cases hvX : v ∈ X
    · by_cases hvI : v ∈ I
      · exact Or.inl (by simp [hvI])
      · by_cases hadj : ∃ y ∈ I ∪ D, G.Adj y v
        · obtain ⟨y, hy, hyv⟩ := hadj
          exact Or.inr ⟨y, by simp only [mem_union] at hy ⊢; tauto, hyv⟩
        · push Not at hadj
          rcases hMdom v ⟨hvX, hvI, hadj⟩ with hv | ⟨m, hm, hmv⟩
          · exact Or.inl (by simp [hv])
          · exact Or.inr ⟨m, by simp [hm], hmv⟩
    · by_cases hadj : ∃ x ∈ I, G.Adj x v
      · obtain ⟨x, hx, hxv⟩ := hadj
        exact Or.inr ⟨x, by simp [hx], hxv⟩
      · push Not at hadj
        rcases hDdom v ⟨hvX, hadj⟩ with hv | ⟨u, hu, huv⟩
        · exact Or.inl (by simp [hv])
        · exact Or.inr ⟨u, by simp [hu], huv⟩

/-- An independent dominating set `C` gives a solution `C \ X` for the forest part of `C ∩ X`. -/
theorem forestSol_of_ids (G : SimpleGraph V) (X C : Finset V) (hC : IsIDS G C) :
    ForestSol G X (C ∩ X) (C \ X) := by
  obtain ⟨hind, hdom⟩ := hC
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [mem_sdiff] at hv
    refine ⟨hv.2, fun x hx hxv => ?_⟩
    exact hind x (mem_of_mem_inter_left hx) v hv.1 hxv
  · intro u hu v hv
    exact hind u (mem_sdiff.1 hu).1 v (mem_sdiff.1 hv).1
  · intro v hv
    rcases hdom v with hvC | ⟨u, huC, huv⟩
    · exact Or.inl (mem_sdiff.2 ⟨hvC, hv.1⟩)
    · by_cases huX : u ∈ X
      · exact absurd huv (hv.2 u (mem_inter.2 ⟨huC, huX⟩))
      · exact Or.inr ⟨u, mem_sdiff.2 ⟨huC, huX⟩, huv⟩

omit [DecidableEq V] in
/-- A minimum solution for the forest part exists as soon as some solution does. -/
theorem exists_minForestSol (G : SimpleGraph V) (X I D0 : Finset V) (h : ForestSol G X I D0) :
    ∃ D, IsMinForestSol G X I D := by
  classical
  have hex : ∃ n, ∃ D : Finset V, ForestSol G X I D ∧ D.card = n := ⟨D0.card, D0, h, rfl⟩
  obtain ⟨D, hD, hcard⟩ := Nat.find_spec hex
  refine ⟨D, hD, ?_⟩
  intro S hS
  rw [hcard]
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

/-- A completion exists: a largest independent set of pending vertices is maximal. -/
theorem exists_completion (G : SimpleGraph V) (X I D : Finset V) :
    ∃ M, IsCompletion G X I D M := by
  classical
  let P : Finset V → Prop := fun M => (∀ x ∈ M, Pending G X I D x) ∧ IsIndependent G M
  have hne : (X.powerset.filter P).Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [P, IsIndependent]⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image (X.powerset.filter P) Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hMmem
  obtain ⟨hMX, hMpend, hMind⟩ := hMmem
  refine ⟨M, hMpend, hMind, ?_⟩
  intro x hx
  by_contra hcon
  push Not at hcon
  obtain ⟨hxM, hxn⟩ := hcon
  have hins : insert x M ∈ X.powerset.filter P := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hx.1 hMX, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact hx
      · exact hMpend y hy
    · intro u hu v hv
      rcases mem_insert.1 hu with hu | hu <;> rcases mem_insert.1 hv with hv | hv
      · rw [hu, hv]; exact G.irrefl
      · rw [hu]; exact fun h => hxn v hv h.symm
      · rw [hv]; exact hxn u hu
      · exact hMind u hu v hv
  have := hMmax _ hins
  rw [Finset.card_insert_of_notMem hxM] at this
  omega

/-- `|I| + |D| ≤ |C|` for the minimum solution `D` of the forest part of `I = C ∩ X`. -/
theorem lower_bound (G : SimpleGraph V) (X C D : Finset V) (hC : IsIDS G C)
    (hD : IsMinForestSol G X (C ∩ X) D) : (C ∩ X).card + D.card ≤ C.card := by
  have h1 : D.card ≤ (C \ X).card := hD.2 _ (forestSol_of_ids G X C hC)
  have h2 : (C ∩ X).card + (C \ X).card = C.card := by
    rw [add_comm]; exact Finset.card_sdiff_add_card_inter C X
  omega

/-- The independent dominating set built at `I = C ∩ X` has at most `|C| + |X \ I|` vertices. -/
theorem choice_card_le (G : SimpleGraph V) (X C D M : Finset V) (hC : IsIDS G C)
    (hD : IsMinForestSol G X (C ∩ X) D) (hM : IsCompletion G X (C ∩ X) D M) :
    ((C ∩ X) ∪ D ∪ M).card + (C ∩ X).card ≤ C.card + X.card := by
  have h1 := lower_bound G X C D hC hD
  have hMsub : M ⊆ X \ (C ∩ X) := by
    intro x hx
    have := hM.1 x hx
    exact mem_sdiff.2 ⟨this.1, this.2.1⟩
  have h2 : M.card ≤ (X \ (C ∩ X)).card := card_le_card hMsub
  have h3 : (X \ (C ∩ X)).card + (C ∩ X).card = X.card :=
    Finset.card_sdiff_add_card_eq_card inter_subset_right
  have h4 : ((C ∩ X) ∪ D ∪ M).card ≤ (C ∩ X).card + D.card + M.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  omega

end AlmostTree

/-!
# The certified candidate `c0`

For every independent set `I ⊆ X` the candidate `c0` forms the choice `(I, D, M)` of `IsChoice` and
keeps the smallest `I ∪ D ∪ M` (`IsC0Output`). It is an independent dominating set (`c0_isIDS`)
with at most `|C| + |X|` vertices for every independent dominating set `C` (`c0_additive`),
`|I| + |D|` of a choice that minimises it is a lower bound on `|C|` (`c0_lower_bound`), and the two
are at most `|X|` apart (`c0_gap`). With a modulator of at most `ε|C|` vertices the cover has at
most `(1 + ε)|C|` vertices (`one_plus_eps`). `forest_free` states that the part of `G` solved by the
forest dynamic program is a forest when `G - X` is.
-/

namespace AlmostTree

open Finset

variable {V : Type*} [DecidableEq V]

/-- `T` is the output of `c0`: the union of a choice that minimises `|I ∪ D ∪ M|` over the choices
of every independent `I ⊆ X`. -/
def IsC0Output (G : SimpleGraph V) (X I D M T : Finset V) : Prop :=
  IsChoice G X I D M ∧ T = I ∪ D ∪ M ∧
    ∀ I' D' M', IsChoice G X I' D' M' → T.card ≤ (I' ∪ D' ∪ M').card

/-- `I ∪ D` has the fewest vertices among the choices: `|I| + |D|` is the certified lower bound. -/
def IsLowerChoice (G : SimpleGraph V) (X I D M : Finset V) : Prop :=
  IsChoice G X I D M ∧ ∀ I' D' M', IsChoice G X I' D' M' → I.card + D.card ≤ I'.card + D'.card

/-- The output of `c0` is an independent dominating set of `G`. -/
theorem c0_isIDS (G : SimpleGraph V) (X I D M T : Finset V) (h : IsC0Output G X I D M T) :
    IsIDS G T := by
  obtain ⟨⟨hI, -, hD, hM⟩, rfl, -⟩ := h
  exact choice_isIDS G X I D M hI hD.1 hM

/-- Every independent dominating set `C` gives a choice at `I = C ∩ X`. -/
theorem exists_choice_of_ids (G : SimpleGraph V) (X C : Finset V) (hC : IsIDS G C) :
    ∃ D M, IsChoice G X (C ∩ X) D M := by
  obtain ⟨D, hD⟩ := exists_minForestSol G X (C ∩ X) (C \ X) (forestSol_of_ids G X C hC)
  obtain ⟨M, hM⟩ := exists_completion G X (C ∩ X) D
  exact ⟨D, M, fun u hu v hv => hC.1 u (mem_of_mem_inter_left hu) v (mem_of_mem_inter_left hv),
    inter_subset_right, hD, hM⟩

/-- The output of `c0` has at most `|C| + |X|` vertices, for every independent dominating set `C`. -/
theorem c0_additive (G : SimpleGraph V) (X I D M T C : Finset V) (h : IsC0Output G X I D M T)
    (hC : IsIDS G C) : T.card ≤ C.card + X.card := by
  obtain ⟨D', M', hch⟩ := exists_choice_of_ids G X C hC
  have h1 := h.2.2 _ D' M' hch
  have h2 := choice_card_le G X C D' M' hC hch.2.2.1 hch.2.2.2
  omega

/-- The certified lower bound: `|I| + |D| ≤ |C|` for every independent dominating set `C`. -/
theorem c0_lower_bound (G : SimpleGraph V) (X I D M C : Finset V) (h : IsLowerChoice G X I D M)
    (hC : IsIDS G C) : I.card + D.card ≤ C.card := by
  obtain ⟨D', M', hch⟩ := exists_choice_of_ids G X C hC
  have h1 := h.2 _ D' M' hch
  have h2 := lower_bound G X C D' hC hch.2.2.1
  omega

/-- The output of `c0` is at most `|X|` above the certified lower bound. -/
theorem c0_gap (G : SimpleGraph V) (X I D M T I0 D0 M0 : Finset V) (h : IsC0Output G X I D M T)
    (h0 : IsLowerChoice G X I0 D0 M0) : T.card ≤ (I0.card + D0.card) + X.card := by
  have h1 := h.2.2 I0 D0 M0 h0.1
  have h2 : (I0 ∪ D0 ∪ M0).card ≤ I0.card + D0.card + M0.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have h3 : M0.card ≤ X.card := by
    refine card_le_card (fun x hx => ?_)
    exact (h0.1.2.2.2.1 x hx).1
  omega

/-- Ratio form, for `|C| > 0`. -/
theorem c0_ratio (G : SimpleGraph V) (X I D M T C : Finset V) (h : IsC0Output G X I D M T)
    (hC : IsIDS G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by exact_mod_cast c0_additive G X I D M T C h hC
  have hc : (0 : ℚ) < C.card := by exact_mod_cast hpos
  have : (1 + (X.card : ℚ) / C.card) * C.card = C.card + X.card := by
    field_simp
  linarith

/-- A modulator of at most `ε|C|` vertices gives at most `(1 + ε)|C|`. -/
theorem one_plus_eps (G : SimpleGraph V) (X I D M T C : Finset V) (ε : ℚ)
    (h : IsC0Output G X I D M T) (hC : IsIDS G C) (hX : (X.card : ℚ) ≤ ε * C.card) :
    (T.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by exact_mod_cast c0_additive G X I D M T C h hC
  linarith

/-- If the output exceeds `(1 + ε)|C|`, the modulator has more than `ε|C|` vertices. -/
theorem modulator_large_of_not_one_plus_eps (G : SimpleGraph V) (X I D M T C : Finset V) (ε : ℚ)
    (h : IsC0Output G X I D M T) (hC : IsIDS G C)
    (hbad : (1 + ε) * (C.card : ℚ) < (T.card : ℚ)) : ε * (C.card : ℚ) < (X.card : ℚ) := by
  have h1 : (T.card : ℚ) ≤ C.card + X.card := by exact_mod_cast c0_additive G X I D M T C h hC
  linarith

/-- An ensemble that keeps a set no larger than the output of `c0` inherits its guarantee. -/
theorem one_plus_eps_of_ensemble_choice (G : SimpleGraph V) (X I D M T0 S C : Finset V) (ε : ℚ)
    (h : IsC0Output G X I D M T0) (hle : S.card ≤ T0.card) (hC : IsIDS G C)
    (hX : (X.card : ℚ) ≤ ε * C.card) : (S.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (T0.card : ℚ) ≤ (1 + ε) * C.card := one_plus_eps G X I D M T0 C ε h hC hX
  have h2 : (S.card : ℚ) ≤ T0.card := by exact_mod_cast hle
  linarith

omit [DecidableEq V] in
/-- The part of `G` solved by the forest dynamic program is a forest when `G - X` is. -/
theorem forest_free (G : SimpleGraph V) (X I : Finset V) (h : ForestOutside G X) :
    (G.induce {v | Free G X I v}).IsAcyclic := by
  let f : G.induce {v | Free G X I v} →g G.induce {v | v ∉ X} :=
    { toFun := fun v => ⟨v.1, v.2.1⟩
      map_rel' := fun hr => hr }
  exact SimpleGraph.IsAcyclic.comap f (fun a b hab => Subtype.ext (Subtype.mk.inj hab)) h

/-- `T` is the output of the guided choices: the smallest `I ∪ D ∪ M` over the choices whose
independent set `I` belongs to the family `Is` (the parts inside `X` proposed by other strategies). -/
def IsGuidedOutput (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (T : Finset V) :
    Prop :=
  (∃ I D M, I ∈ Is ∧ IsChoice G X I D M ∧ T = I ∪ D ∪ M) ∧
    ∀ I ∈ Is, ∀ D M, IsChoice G X I D M → T.card ≤ (I ∪ D ∪ M).card

/-- The guided output is an independent dominating set. -/
theorem guided_isIDS (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (T : Finset V)
    (h : IsGuidedOutput G X Is T) : IsIDS G T := by
  obtain ⟨I, D, M, -, ⟨hI, -, hD, hM⟩, rfl⟩ := h.1
  exact choice_isIDS G X I D M hI hD.1 hM

/-- If the part `C ∩ X` of an independent dominating set `C` is among the guided choices, the
guided output has at most `|C| + |X|` vertices. -/
theorem guided_additive (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (T C : Finset V)
    (h : IsGuidedOutput G X Is T) (hC : IsIDS G C) (hmem : C ∩ X ∈ Is) :
    T.card ≤ C.card + X.card := by
  obtain ⟨D, M, hch⟩ := exists_choice_of_ids G X C hC
  have h1 := h.2 _ hmem D M hch
  have h2 := choice_card_le G X C D M hC hch.2.2.1 hch.2.2.2
  omega

end AlmostTree

/-!
# Formula graphs are almost-trees

A formula in conjunctive normal form over the variables `Fin N` has `q` clauses `cl i`, each a
finset of literals `(j, b)` (`b = true` for `x_j`, `b = false` for `¬x_j`). The graph
`formulaGraph cl t` has one vertex per literal and `t` copies of every clause; the two literals of a
variable are adjacent, and every copy of a clause is adjacent to its literals.

The literal vertices `litSet` form a feedback vertex set with `2N` vertices: the clause vertices are
pairwise non-adjacent (`literals_forest`). A satisfying assignment gives an independent dominating
set of `N` vertices (`assign_isIDS`, `card_assignSet`); an independent dominating set that contains a
copy of a clause contains all `t` of them (`clause_copies`), hence has at least `t` vertices; an
independent dominating set with fewer than `t` vertices contains no clause vertex and is a
satisfying assignment (`decode_of_card_lt`). So every multiplicative guarantee `ρ` with `ρN < t`, and
every additive guarantee `i(G) + c|X|` with `N + c(2N) < t`, decides satisfiability
(`ratio_decides`, `additive_decides`).
-/

namespace AlmostTree

open Finset

/-- A literal: a variable and a sign. -/
abbrev Lit (N : ℕ) := Fin N × Bool

/-- Vertices of the formula graph: literals, and copies `(i, r)` of the clauses. -/
abbrev FVertex (N q t : ℕ) := Lit N ⊕ (Fin q × Fin t)

/-- Adjacency of the formula graph. -/
def FormulaRel {N q t : ℕ} (cl : Fin q → Finset (Lit N)) : FVertex N q t → FVertex N q t → Prop
  | .inl a, .inl b => a.1 = b.1 ∧ a.2 ≠ b.2
  | .inr c, .inl b => b ∈ cl c.1
  | .inl a, .inr c => a ∈ cl c.1
  | .inr _, .inr _ => False

/-- The graph of a formula with `t` copies of every clause. -/
def formulaGraph {N q : ℕ} (cl : Fin q → Finset (Lit N)) (t : ℕ) : SimpleGraph (FVertex N q t) where
  Adj := FormulaRel cl
  symm := ⟨by
    rintro (a | a) (b | b) h <;> simp only [FormulaRel] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (_ | _) h <;> simp [FormulaRel] at h⟩

/-- `τ` satisfies the formula: every clause has a literal made true by `τ`. -/
def Satisfies {N q : ℕ} (cl : Fin q → Finset (Lit N)) (τ : Fin N → Bool) : Prop :=
  ∀ i, ∃ ℓ ∈ cl i, τ ℓ.1 = ℓ.2

/-- The literal vertices. -/
def litSet (N q t : ℕ) : Finset (FVertex N q t) :=
  (univ : Finset (Lit N)).map Function.Embedding.inl

/-- The literal vertices of the literals made true by `τ`. -/
def assignSet {N : ℕ} (q t : ℕ) (τ : Fin N → Bool) : Finset (FVertex N q t) :=
  (univ : Finset (Fin N)).image (fun j => Sum.inl (j, τ j))

/-- The assignment read off a set of vertices: `x_j` is true when its literal vertex is in `D`. -/
def readAssign {N q t : ℕ} (D : Finset (FVertex N q t)) : Fin N → Bool :=
  fun j => decide (Sum.inl (j, true) ∈ D)

variable {N q t : ℕ} (cl : Fin q → Finset (Lit N))

theorem adj_iff (u v : FVertex N q t) : (formulaGraph cl t).Adj u v ↔ FormulaRel cl u v := Iff.rfl

theorem mem_assignSet (τ : Fin N → Bool) (v : FVertex N q t) :
    v ∈ assignSet q t τ ↔ ∃ j, Sum.inl (j, τ j) = v := by
  simp [assignSet]

theorem card_litSet : (litSet N q t).card = 2 * N := by
  simp [litSet, Fintype.card_prod, mul_comm]

theorem card_assignSet (τ : Fin N → Bool) : (assignSet q t τ).card = N := by
  rw [assignSet, card_image_of_injective _ (fun a b h => (Prod.mk.inj (Sum.inl_injective h)).1)]
  simp

/-- The literal vertices form a feedback vertex set: the clause vertices are pairwise
non-adjacent, so the rest of the graph is a forest. -/
theorem literals_forest : ForestOutside (formulaGraph cl t) (litSet N q t) := by
  refine SimpleGraph.IsAcyclic.anti (G' := ⊥) ?_ SimpleGraph.isAcyclic_bot
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  have ha' : a ∉ litSet N q t := ha
  have hb' : b ∉ litSet N q t := hb
  have h' : FormulaRel cl a b := h
  rcases a with a | a
  · exact absurd (by simp [litSet]) ha'
  rcases b with b | b
  · exact absurd (by simp [litSet]) hb'
  exact h'.elim

/-- A satisfying assignment gives an independent dominating set with `N` vertices. -/
theorem assign_isIDS (τ : Fin N → Bool) (hτ : Satisfies cl τ) :
    IsIDS (formulaGraph cl t) (assignSet q t τ) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨j, rfl⟩ := (mem_assignSet τ u).1 hu
    obtain ⟨j', rfl⟩ := (mem_assignSet τ v).1 hv
    obtain ⟨h1, h2⟩ := (adj_iff cl _ _).1 huv
    simp only at h1 h2
    subst h1
    exact h2 rfl
  · rintro (⟨j, b⟩ | ⟨i, r⟩)
    · by_cases hb : τ j = b
      · left
        exact (mem_assignSet τ _).2 ⟨j, by rw [hb]⟩
      · right
        refine ⟨Sum.inl (j, τ j), (mem_assignSet τ _).2 ⟨j, rfl⟩, ?_⟩
        exact (adj_iff cl _ _).2 ⟨rfl, hb⟩
    · right
      obtain ⟨ℓ, hℓ, htrue⟩ := hτ i
      refine ⟨Sum.inl (ℓ.1, τ ℓ.1), (mem_assignSet τ _).2 ⟨ℓ.1, rfl⟩, ?_⟩
      refine (adj_iff cl _ _).2 ?_
      show (ℓ.1, τ ℓ.1) ∈ cl i
      rw [htrue]
      exact hℓ

/-- An independent dominating set that contains one copy of a clause contains all of them. -/
theorem clause_copies {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    {i : Fin q} {r : Fin t} (hr : Sum.inr (i, r) ∈ D) (s : Fin t) : Sum.inr (i, s) ∈ D := by
  rcases hD.2 (Sum.inr (i, s)) with h | ⟨u, hu, hus⟩
  · exact h
  · exfalso
    have hus' : FormulaRel cl u (Sum.inr (i, s)) := hus
    rcases u with ℓ | c
    · have hℓ : ℓ ∈ cl i := hus'
      exact hD.1 _ hu _ hr ((adj_iff cl _ _).2 hℓ)
    · exact hus'.elim

/-- An independent dominating set that contains a clause vertex has at least `t` vertices. -/
theorem card_ge_of_clause {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    {i : Fin q} {r : Fin t} (hr : Sum.inr (i, r) ∈ D) : t ≤ D.card := by
  have hsub : (univ : Finset (Fin t)).image (fun s => (Sum.inr (i, s) : FVertex N q t)) ⊆ D := by
    intro v hv
    simp only [mem_image, mem_univ, true_and] at hv
    obtain ⟨s, rfl⟩ := hv
    exact clause_copies cl hD hr s
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ (fun a b h => by simpa using h)] at h1
  simpa using h1

/-- An independent dominating set with no clause vertex is a satisfying assignment. -/
theorem decode (ht : 0 < t) {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D)
    (hno : ∀ c, Sum.inr c ∉ D) : Satisfies cl (readAssign D) := by
  intro i
  rcases hD.2 (Sum.inr (i, ⟨0, ht⟩)) with h | ⟨u, hu, hui⟩
  · exact absurd h (hno _)
  have hui' : FormulaRel cl u (Sum.inr (i, ⟨0, ht⟩)) := hui
  rcases u with ⟨j, b⟩ | c
  · have hmem : (j, b) ∈ cl i := hui'
    refine ⟨(j, b), hmem, ?_⟩
    cases b with
    | true => simp [readAssign, hu]
    | false =>
      have hnot : Sum.inl (j, true) ∉ D := by
        intro hT
        exact hD.1 _ hu _ hT ((adj_iff cl _ _).2 ⟨rfl, by simp⟩)
      simp [readAssign, hnot]
  · exact hui'.elim

/-- An independent dominating set with fewer than `t` vertices is a satisfying assignment. -/
theorem decode_of_card_lt (ht : 0 < t) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hlt : D.card < t) : Satisfies cl (readAssign D) := by
  refine decode cl ht hD (fun c hc => ?_)
  have := card_ge_of_clause cl hD (r := c.2) (i := c.1) hc
  omega

/-- If the formula is unsatisfiable, every independent dominating set has at least `t` vertices. -/
theorem unsat_card (ht : 0 < t) (hun : ¬ ∃ τ, Satisfies cl τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) : t ≤ D.card := by
  by_contra h
  exact hun ⟨_, decode_of_card_lt cl ht hD (by omega)⟩

/-- A set within a factor `ρ` of every independent dominating set decides satisfiability when
`ρN < t`: the formula is satisfiable exactly when the set has fewer than `t` vertices. -/
theorem ratio_decides (ρ : ℕ) (hρ : ρ * N < t) {S : Finset (FVertex N q t)}
    (hS : IsIDS (formulaGraph cl t) S)
    (hbound : ∀ C : Finset (FVertex N q t), IsIDS (formulaGraph cl t) C → S.card ≤ ρ * C.card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < t := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := hbound _ (assign_isIDS cl τ hτ)
    rw [card_assignSet] at h1
    omega
  · intro hlt
    exact ⟨_, decode_of_card_lt cl (by omega) hS hlt⟩

/-- A set within `i(G) + c|X|` of every independent dominating set, `X` the literal vertices,
decides satisfiability when `N + c(2N) < t`. -/
theorem additive_decides (c : ℕ) (hc : N + c * (2 * N) < t) {S : Finset (FVertex N q t)}
    (hS : IsIDS (formulaGraph cl t) S)
    (hbound : ∀ C : Finset (FVertex N q t), IsIDS (formulaGraph cl t) C →
      S.card ≤ C.card + c * (litSet N q t).card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < t := by
  rw [card_litSet] at hbound
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := hbound _ (assign_isIDS cl τ hτ)
    rw [card_assignSet] at h1
    omega
  · intro hlt
    exact ⟨_, decode_of_card_lt cl (by omega) hS hlt⟩

/-- At the independent set `I` of a satisfying assignment, the forest part is empty: no clause
vertex is free and no literal vertex is pending, so the choice is `(I, ∅, ∅)`. -/
theorem assign_choice [DecidableEq (FVertex N q t)] (τ : Fin N → Bool) (hτ : Satisfies cl τ) :
    IsChoice (formulaGraph cl t) (litSet N q t) (assignSet q t τ) ∅ ∅ := by
  refine ⟨(assign_isIDS cl τ hτ).1, ?_, ⟨⟨by simp, by simp [IsIndependent], ?_⟩, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨j, rfl⟩ := (mem_assignSet τ v).1 hv
    simp [litSet]
  · rintro v ⟨hvX, hvI⟩
    exfalso
    rcases v with ℓ | ⟨i, r⟩
    · exact hvX (by simp [litSet])
    · obtain ⟨ℓ, hℓ, htrue⟩ := hτ i
      refine hvI _ ((mem_assignSet τ _).2 ⟨ℓ.1, rfl⟩) ((adj_iff cl _ _).2 ?_)
      show (ℓ.1, τ ℓ.1) ∈ cl i
      rw [htrue]
      exact hℓ
  · intro D' _
    simp
  · refine ⟨by simp, by simp [IsIndependent], ?_⟩
    rintro x ⟨hxX, hxI, hxn⟩
    exfalso
    rcases x with ⟨j, b⟩ | c
    · have hb : τ j ≠ b := by
        intro h
        exact hxI ((mem_assignSet τ _).2 ⟨j, by rw [h]⟩)
      exact hxn (Sum.inl (j, τ j)) (mem_union_left _ ((mem_assignSet τ _).2 ⟨j, rfl⟩))
        ((adj_iff cl _ _).2 ⟨rfl, hb⟩)
    · simp [litSet] at hxX

/-- On a formula graph with `N < t`, the output `T` of `c0` with the literal vertices as the
modulator has at most `N` vertices exactly when the formula is satisfiable. -/
theorem c0_decides [DecidableEq (FVertex N q t)] (hN : N < t) {I D M T : Finset (FVertex N q t)}
    (h : IsC0Output (formulaGraph cl t) (litSet N q t) I D M T) :
    (∃ τ, Satisfies cl τ) ↔ T.card ≤ N := by
  constructor
  · rintro ⟨τ, hτ⟩
    have h1 := h.2.2 _ _ _ (assign_choice cl τ hτ)
    simp only [union_empty, card_assignSet] at h1
    exact h1
  · intro hT
    by_contra hun
    have := unsat_card cl (by omega) hun (c0_isIDS _ _ _ _ _ _ h)
    omega

end AlmostTree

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

/-!
# The output of Siriaisa

Siriaisa returns `c18`, an independent dominating set no larger than any of its candidates; in
particular no larger than the output of `c0` (with every independent subset of the modulator `X`, or
with the guided choices), and with one vertex when the graph has an independent dominating set of
at most one vertex (the candidate `c3`). `IsSiriaisaOutput` and `IsGuidedSiriaisaOutput` record
exactly these properties of the output `S`, and the theorems below are stated for `S`.
-/

namespace AlmostTree

open Finset

variable {V : Type*} [DecidableEq V]

/-- `S` has the properties of the output `c18` of Siriaisa with `c0` enumerating every independent
subset of `X`. -/
def IsSiriaisaOutput (G : SimpleGraph V) (X S : Finset V) : Prop :=
  IsIDS G S ∧ (∃ I D M T, IsC0Output G X I D M T ∧ S.card ≤ T.card) ∧
    ((∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)

/-- `S` has the properties of the output `c18` of Siriaisa in the linear-time configuration, in which
`c0` takes the guided choices `Is`. -/
def IsGuidedSiriaisaOutput (G : SimpleGraph V) (X : Finset V) (Is : List (Finset V)) (S : Finset V) :
    Prop :=
  IsIDS G S ∧ (∃ T, IsGuidedOutput G X Is T ∧ S.card ≤ T.card) ∧
    ((∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)

/-- The output of Siriaisa has at most `|C| + |X|` vertices for every independent dominating set
`C`. -/
theorem siriaisa_additive {G : SimpleGraph V} {X S C : Finset V} (h : IsSiriaisaOutput G X S)
    (hC : IsIDS G C) : S.card ≤ C.card + X.card := by
  obtain ⟨-, ⟨I, D, M, T, hT, hle⟩, -⟩ := h
  have := c0_additive G X I D M T C hT hC
  omega

/-- `|X| ≤ ε|C|` gives at most `(1 + ε)|C|` for the output of Siriaisa. -/
theorem siriaisa_one_plus_eps {G : SimpleGraph V} {X S C : Finset V} (ε : ℚ)
    (h : IsSiriaisaOutput G X S) (hC : IsIDS G C) (hX : (X.card : ℚ) ≤ ε * C.card) :
    (S.card : ℚ) ≤ (1 + ε) * C.card := by
  have h1 : (S.card : ℚ) ≤ C.card + X.card := by exact_mod_cast siriaisa_additive h hC
  linarith

/-- With a modulator of at most `s ≥ 2` vertices the output of Siriaisa is within `s`. -/
theorem siriaisa_sqrt_ratio {G : SimpleGraph V} {X S C : Finset V} (s : ℕ)
    (h : IsSiriaisaOutput G X S) (hX : X.card ≤ s) (hs : 2 ≤ s) (hC : IsIDS G C) :
    S.card ≤ s * C.card := by
  obtain ⟨-, ⟨I, D, M, T, hT, hle⟩, hone⟩ := h
  exact c0_sqrt_ratio G X I D M T S C s hT hle hone hX hs hC

/-- Linear-time configuration: at most `|C| + |X|` vertices when `C ∩ X` is a guided choice. -/
theorem guided_siriaisa_additive {G : SimpleGraph V} {X S C : Finset V} {Is : List (Finset V)}
    (h : IsGuidedSiriaisaOutput G X Is S) (hC : IsIDS G C) (hmem : C ∩ X ∈ Is) :
    S.card ≤ C.card + X.card := by
  obtain ⟨-, ⟨T, hT, hle⟩, -⟩ := h
  have := guided_additive G X Is T C hT hC hmem
  omega

/-- Linear-time configuration: within `s` when `D* ∩ X` is a guided choice for a minimum `D*`. -/
theorem guided_siriaisa_sqrt_ratio {G : SimpleGraph V} {X S Dopt C : Finset V}
    {Is : List (Finset V)} (s : ℕ) (h : IsGuidedSiriaisaOutput G X Is S) (hX : X.card ≤ s)
    (hs : 2 ≤ s) (hopt : IsIDS G Dopt) (hmin : ∀ C', IsIDS G C' → Dopt.card ≤ C'.card)
    (hmem : Dopt ∩ X ∈ Is) (hC : IsIDS G C) : S.card ≤ s * C.card := by
  obtain ⟨-, ⟨T, hT, hle⟩, hone⟩ := h
  exact guided_sqrt_ratio G X T S Dopt C Is s hT hle hone hX hs hopt hmin hmem hC

/-- Certificate of the output: for a choice `(I0, D0, M0)` minimising `|I| + |D|`, the computed
value `L = |I0| + |D0|` satisfies `L ≤ |C|` for every independent dominating set `C`, and
`L ≤ |S| ≤ L + |X|`. -/
theorem siriaisa_certificate {G : SimpleGraph V} {X S I0 D0 M0 : Finset V}
    (h : IsSiriaisaOutput G X S) (h0 : IsLowerChoice G X I0 D0 M0) :
    (∀ C, IsIDS G C → I0.card + D0.card ≤ C.card) ∧
      I0.card + D0.card ≤ S.card ∧ S.card ≤ I0.card + D0.card + X.card := by
  obtain ⟨hS, ⟨I, D, M, T, hT, hle⟩, -⟩ := h
  refine ⟨fun C hC => c0_lower_bound G X I0 D0 M0 C h0 hC,
    c0_lower_bound G X I0 D0 M0 S h0 hS, ?_⟩
  have := c0_gap G X I D M T I0 D0 M0 hT h0
  omega

/-- The certified ratio: `|S| ≤ (1 + |X|/L) |C|` for every independent dominating set `C`. -/
theorem siriaisa_certified_ratio {G : SimpleGraph V} {X S I0 D0 M0 C : Finset V}
    (h : IsSiriaisaOutput G X S) (h0 : IsLowerChoice G X I0 D0 M0)
    (hL : 0 < I0.card + D0.card) (hC : IsIDS G C) :
    (S.card : ℚ) ≤ (1 + (X.card : ℚ) / (I0.card + D0.card)) * C.card := by
  obtain ⟨hlow, -, hup⟩ := siriaisa_certificate h h0
  have h1 : (S.card : ℚ) ≤ (I0.card + D0.card : ℕ) + X.card := by exact_mod_cast hup
  have h2 : ((I0.card + D0.card : ℕ) : ℚ) ≤ C.card := by exact_mod_cast hlow C hC
  have hLq : (0 : ℚ) < ((I0.card + D0.card : ℕ) : ℚ) := by exact_mod_cast hL
  push_cast at h1 h2 hLq
  have hX : (0 : ℚ) ≤ X.card := by positivity
  have key : ((I0.card : ℚ) + D0.card) + X.card ≤
      (1 + (X.card : ℚ) / (I0.card + D0.card)) * C.card := by
    have e : (1 + (X.card : ℚ) / (I0.card + D0.card)) * C.card =
        C.card + X.card * (C.card / (I0.card + D0.card)) := by
      field_simp
    rw [e]
    have : (1 : ℚ) ≤ C.card / (I0.card + D0.card) := by
      rw [le_div_iff₀ hLq]; linarith
    nlinarith
  linarith

/-- If the output reaches the certified lower bound, it is a minimum independent dominating set. -/
theorem siriaisa_optimal_of_eq {G : SimpleGraph V} {X S I0 D0 M0 : Finset V}
    (h : IsSiriaisaOutput G X S) (h0 : IsLowerChoice G X I0 D0 M0)
    (heq : S.card = I0.card + D0.card) : ∀ C, IsIDS G C → S.card ≤ C.card := by
  intro C hC
  have := (siriaisa_certificate h h0).1 C hC
  omega

/-- With an empty modulator (a forest) the output is a minimum independent dominating set. -/
theorem siriaisa_forest {G : SimpleGraph V} {S : Finset V} (h : IsSiriaisaOutput G ∅ S) :
    ∀ C, IsIDS G C → S.card ≤ C.card := by
  intro C hC
  have := siriaisa_additive h hC
  simpa using this

end AlmostTree

namespace AlmostTree

open Finset

variable {N q t : ℕ} (cl : Fin q → Finset (Lit N))

/-- On a formula graph with `N < t` and the literal vertices as the modulator, the output of
Siriaisa has at most `N` vertices exactly when the formula is satisfiable. -/
theorem siriaisa_decides [DecidableEq (FVertex N q t)] (hN : N < t) {S : Finset (FVertex N q t)}
    (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) :
    (∃ τ, Satisfies cl τ) ↔ S.card ≤ N := by
  obtain ⟨hS, ⟨I, D, M, T, hT, hle⟩, -⟩ := h
  constructor
  · intro hsat
    have := (c0_decides cl hN hT).1 hsat
    omega
  · intro hSN
    exact ⟨_, decode_of_card_lt cl (by omega) hS (by omega)⟩

/-- On a formula graph with `N < t`, an output of Siriaisa in the linear-time configuration with at
most `N` vertices is a satisfying assignment, and it has at most `N` vertices whenever a guided
choice is the set of the literals made true by a satisfying assignment. -/
theorem guided_siriaisa_formula [DecidableEq (FVertex N q t)] (hN : N < t)
    {S : Finset (FVertex N q t)} {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) :
    (S.card ≤ N → Satisfies cl (readAssign S)) ∧
      (∀ τ, Satisfies cl τ → assignSet q t τ ∈ Is → S.card ≤ N) := by
  obtain ⟨hS, ⟨T, hT, hle⟩, -⟩ := h
  refine ⟨fun hSN => decode_of_card_lt cl (by omega) hS (by omega), fun τ hτ hmem => ?_⟩
  have h1 := hT.2 _ hmem ∅ ∅ (assign_choice cl τ hτ)
  simp only [union_empty, card_assignSet] at h1
  omega


/-- With `N < t`, every independent dominating set of the formula graph has at least `N`
vertices. -/
theorem ids_card_ge (hN : N < t) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) : N ≤ D.card := by
  by_cases hc : ∃ c, Sum.inr c ∈ D
  · obtain ⟨c, hc⟩ := hc
    have := card_ge_of_clause cl hD (i := c.1) (r := c.2) hc
    omega
  · push Not at hc
    classical
    let f : Fin N → FVertex N q t := fun j =>
      if Sum.inl (j, true) ∈ D then Sum.inl (j, true) else Sum.inl (j, false)
    have hmaps : ∀ j ∈ (univ : Finset (Fin N)), f j ∈ D := by
      intro j _
      by_cases hT : Sum.inl (j, true) ∈ D
      · simp [f, hT]
      · simp only [f, hT, ite_false]
        rcases hD.2 (Sum.inl (j, true)) with h | ⟨u, hu, hadj⟩
        · exact absurd h hT
        · have hadj' : FormulaRel cl u (Sum.inl (j, true)) := hadj
          rcases u with ⟨a, b⟩ | c
          · obtain ⟨h1, h2⟩ := hadj'
            simp only at h1 h2
            subst h1
            cases b
            · exact hu
            · exact absurd rfl h2
          · exact absurd hu (hc c)
    have hinj : Set.InjOn f (univ : Finset (Fin N)) := by
      intro a _ b _ hab
      by_cases ha : Sum.inl (a, true) ∈ D <;> by_cases hb : Sum.inl (b, true) ∈ D <;>
        simp [f, ha, hb] at hab <;> exact hab
    have := card_le_card_of_injOn f hmaps hinj
    simpa using this

/-- On a formula graph with `N < t` and the literal vertices as the modulator, if the formula is
satisfiable the output of Siriaisa has exactly `N` vertices and is a minimum independent dominating
set. -/
theorem siriaisa_formula_optimal [DecidableEq (FVertex N q t)] (hN : N < t)
    {S : Finset (FVertex N q t)} (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S)
    (hsat : ∃ τ, Satisfies cl τ) :
    S.card = N ∧ ∀ C, IsIDS (formulaGraph cl t) C → S.card ≤ C.card := by
  have h1 := (siriaisa_decides cl hN h).1 hsat
  have h2 := ids_card_ge cl hN h.1
  refine ⟨by omega, fun C hC => ?_⟩
  have := ids_card_ge cl hN hC
  omega

/-- A set of literal vertices that is independent has at most `N` vertices: it holds at most one
literal vertex of every variable. -/
theorem card_le_of_no_clause {D : Finset (FVertex N q t)} (hD : IsIndependent (formulaGraph cl t) D)
    (hno : ∀ c, Sum.inr c ∉ D) : D.card ≤ N := by
  let g : FVertex N q t → ℕ := Sum.elim (fun ℓ => (ℓ.1 : ℕ)) (fun _ => N)
  have hmaps : ∀ v ∈ D, g v ∈ Finset.range N := by
    rintro (ℓ | c) hv
    · simp [g, ℓ.1.isLt]
    · exact absurd hv (hno c)
  have hinj : Set.InjOn g D := by
    rintro (⟨j, b⟩ | c) hu (⟨j', b'⟩ | c') hv h
    · simp only [g, Sum.elim_inl] at h
      have hj : j = j' := Fin.ext h
      subst hj
      by_cases hb : b = b'
      · rw [hb]
      · exact absurd ((adj_iff cl (Sum.inl (j, b)) (Sum.inl (j, b'))).2 ⟨rfl, hb⟩)
          (hD _ (Finset.mem_coe.1 hu) _ (Finset.mem_coe.1 hv))
    · exact absurd (Finset.mem_coe.1 hv) (hno c')
    · exact absurd (Finset.mem_coe.1 hu) (hno c)
    · exact absurd (Finset.mem_coe.1 hu) (hno c)
  have := card_le_card_of_injOn g hmaps hinj
  simpa using this

/-- Dichotomy on formula graphs with `N < t`: an independent dominating set either has exactly `N`
vertices, and then it is a satisfying assignment and a minimum independent dominating set, or it has
at least `t` vertices. -/
theorem formula_dichotomy (hN : N < t) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) :
    (D.card = N ∧ Satisfies cl (readAssign D) ∧ ∀ C, IsIDS (formulaGraph cl t) C → D.card ≤ C.card)
      ∨ t ≤ D.card := by
  by_cases hc : ∃ c, Sum.inr c ∈ D
  · obtain ⟨c, hc⟩ := hc
    exact Or.inr (card_ge_of_clause cl hD (i := c.1) (r := c.2) hc)
  · push Not at hc
    have h1 := card_le_of_no_clause cl hD.1 hc
    have h2 := ids_card_ge cl hN hD
    refine Or.inl ⟨by omega, decode cl (by omega) hD hc, fun C hC => ?_⟩
    have := ids_card_ge cl hN hC
    omega

/-- An independent dominating set of `N` vertices of a formula graph with `N < t` is a minimum
independent dominating set and a satisfying assignment. -/
theorem formula_card_eq_optimal (hN : N < t) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card = N) :
    Satisfies cl (readAssign D) ∧ ∀ C, IsIDS (formulaGraph cl t) C → D.card ≤ C.card := by
  rcases formula_dichotomy cl hN hD with ⟨-, h1, h2⟩ | h
  · exact ⟨h1, h2⟩
  · omega

/-- An independent dominating set of `N` vertices of a formula graph with `N < t` is the set of the
literal vertices made true by its own assignment. -/
theorem formula_eq_assignSet (hN : N < t) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card = N) : D = assignSet q t (readAssign D) := by
  have hno : ∀ c, Sum.inr c ∉ D := by
    intro c hc
    have := card_ge_of_clause cl hD (i := c.1) (r := c.2) hc
    omega
  ext v
  rw [mem_assignSet]
  rcases v with ⟨j, b⟩ | c
  · constructor
    · intro hv
      refine ⟨j, ?_⟩
      cases b with
      | true => simp [readAssign, hv]
      | false =>
        have hT : Sum.inl (j, true) ∉ D := by
          intro hT
          exact hD.1 _ hv _ hT ((adj_iff cl (Sum.inl (j, false)) (Sum.inl (j, true))).2 ⟨rfl, by simp⟩)
        simp [readAssign, hT]
    · rintro ⟨j', hj'⟩
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hj'
      obtain ⟨rfl, hb⟩ := hj'
      by_cases hT : Sum.inl (j', true) ∈ D
      · have : b = true := by rw [← hb]; simp [readAssign, hT]
        rw [this]; exact hT
      · have : b = false := by rw [← hb]; simp [readAssign, hT]
        rw [this]
        rcases hD.2 (Sum.inl (j', true)) with h | ⟨u, hu, hadj⟩
        · exact absurd h hT
        · have hadj' : FormulaRel cl u (Sum.inl (j', true)) := hadj
          rcases u with ⟨a, b'⟩ | c'
          · obtain ⟨h1, h2⟩ := hadj'
            simp only at h1 h2
            subst h1
            cases b'
            · exact hu
            · exact absurd rfl h2
          · exact absurd hu (hno c')
  · simp only [reduceCtorEq, exists_false, iff_false]
    exact hno c

/-- With a unique satisfying assignment `τ`, the only independent dominating set of `N` vertices,
hence the only minimum one, is the set of the literal vertices made true by `τ`. -/
theorem formula_unique (hN : N < t) (τ : Fin N → Bool)
    (huniq : ∀ τ', Satisfies cl τ' → τ' = τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card = N) : D = assignSet q t τ := by
  have h1 := formula_eq_assignSet cl hN hD hcard
  have h2 := (formula_card_eq_optimal cl hN hD hcard).1
  rw [h1, huniq _ h2]

/-- With a unique satisfying assignment `τ`, the output of Siriaisa with `c0` enumerating every
independent subset of the literal vertices is the set of the literal vertices made true by `τ`. -/
theorem siriaisa_unique_planted [DecidableEq (FVertex N q t)] (hN : N < t) (τ : Fin N → Bool)
    (hτ : Satisfies cl τ) (huniq : ∀ τ', Satisfies cl τ' → τ' = τ) {S : Finset (FVertex N q t)}
    (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) : S = assignSet q t τ :=
  formula_unique cl hN τ huniq h.1 (siriaisa_formula_optimal cl hN h ⟨τ, hτ⟩).1

/-- Linear-time configuration: the output has exactly `N` vertices, and is then a satisfying
assignment and a minimum independent dominating set, or has at least `t` vertices. -/
theorem guided_formula_outcome [DecidableEq (FVertex N q t)] (hN : N < t)
    {S : Finset (FVertex N q t)} {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) :
    (S.card = N ∧ Satisfies cl (readAssign S) ∧
      ∀ C, IsIDS (formulaGraph cl t) C → S.card ≤ C.card) ∨ t ≤ S.card :=
  formula_dichotomy cl hN h.1

/-- Linear-time configuration with a unique satisfying assignment `τ`: if the set of the literal
vertices made true by `τ` is a guided choice, the output is that set. -/
theorem guided_unique_planted [DecidableEq (FVertex N q t)] (hN : N < t) (τ : Fin N → Bool)
    (hτ : Satisfies cl τ) (huniq : ∀ τ', Satisfies cl τ' → τ' = τ) {S : Finset (FVertex N q t)}
    {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S)
    (hmem : assignSet q t τ ∈ Is) : S = assignSet q t τ := by
  have h1 := (guided_siriaisa_formula cl hN h).2 τ hτ hmem
  have h2 := ids_card_ge cl hN h.1
  exact formula_unique cl hN τ huniq h.1 (by omega)

/-- Linear-time configuration: an output with at least `t` vertices shows that no guided choice is
the set of the literal vertices made true by a satisfying assignment. -/
theorem guided_miss_of_large [DecidableEq (FVertex N q t)] (hN : N < t)
    {S : Finset (FVertex N q t)} {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) (hS : t ≤ S.card)
    (τ : Fin N → Bool) (hτ : Satisfies cl τ) : assignSet q t τ ∉ Is := by
  intro hmem
  have := (guided_siriaisa_formula cl hN h).2 τ hτ hmem
  omega

/-- For an unsatisfiable formula whose clauses have at most `t` literals and never contain both
literals of a variable, every independent dominating set of the formula graph has at least `t + N`
vertices. -/
theorem unsat_card_ge (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i) (hun : ¬ ∃ τ, Satisfies cl τ)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) : t + N ≤ D.card := by
  classical
  -- the clauses with a copy in `D`
  let H : Finset (Fin q) := univ.filter (fun i => ∃ r, (Sum.inr (i, r) : FVertex N q t) ∈ D)
  have hH : ∀ i ∈ H, ∀ r, (Sum.inr (i, r) : FVertex N q t) ∈ D := by
    intro i hi r
    obtain ⟨r0, hr0⟩ := (mem_filter.1 hi).2
    exact clause_copies cl hD hr0 r
  have hk : 1 ≤ H.card := by
    rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    intro hempty
    refine hun ⟨_, decode cl ht hD (fun c hc => ?_)⟩
    have : c.1 ∈ H := mem_filter.2 ⟨mem_univ _, c.2, hc⟩
    rw [hempty] at this
    simp at this
  -- the variables with no literal vertex in `D`
  let Λ : Finset (Fin N) :=
    univ.filter (fun j => (Sum.inl (j, true) : FVertex N q t) ∉ D ∧ Sum.inl (j, false) ∉ D)
  -- a missing literal vertex is dominated by a copy of a clause of `H` that contains the literal
  have hwit : ∀ j ∈ Λ, ∀ b : Bool, ∃ i ∈ H, (j, b) ∈ cl i := by
    intro j hj b
    obtain ⟨hT, hF⟩ := (mem_filter.1 hj).2
    have hnot : (Sum.inl (j, b) : FVertex N q t) ∉ D := by cases b <;> assumption
    rcases hD.2 (Sum.inl (j, b)) with h | ⟨u, hu, hadj⟩
    · exact absurd h hnot
    · have hadj' : FormulaRel cl u (Sum.inl (j, b)) := hadj
      rcases u with ⟨a, b'⟩ | ⟨i, r⟩
      · obtain ⟨h1, h2⟩ := hadj'
        simp only at h1 h2
        subst h1
        cases b <;> cases b' <;> simp_all
      · exact ⟨i, mem_filter.2 ⟨mem_univ _, r, hu⟩, hadj'⟩
  -- clause part
  let A : Finset (FVertex N q t) := (H ×ˢ (univ : Finset (Fin t))).image Sum.inr
  have hA : A ⊆ D := by
    intro v hv
    simp only [A, mem_image, mem_product, mem_univ, and_true] at hv
    obtain ⟨⟨i, r⟩, hi, rfl⟩ := hv
    exact hH i hi r
  have hAcard : A.card = H.card * t := by
    rw [card_image_of_injective _ Sum.inr_injective, card_product, card_univ, Fintype.card_fin]
  -- literal part
  let f : Fin N → FVertex N q t := fun j =>
    if (Sum.inl (j, true) : FVertex N q t) ∈ D then Sum.inl (j, true) else Sum.inl (j, false)
  let B : Finset (FVertex N q t) := (univ \ Λ).image f
  have hB : B ⊆ D := by
    intro v hv
    simp only [B, mem_image, mem_sdiff, mem_univ, true_and] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    simp only [Λ, mem_filter, mem_univ, true_and, not_and, not_not] at hj
    by_cases hT : (Sum.inl (j, true) : FVertex N q t) ∈ D
    · simp [f, hT]
    · simp only [f, hT, ite_false]; exact hj hT
  have hBcard : B.card = N - Λ.card := by
    rw [card_image_of_injective]
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    · intro a b hab
      simp only [f] at hab
      split_ifs at hab <;> simp_all
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro v hvA hvB
    simp only [A, mem_image] at hvA
    simp only [B, mem_image] at hvB
    obtain ⟨_, _, rfl⟩ := hvA
    obtain ⟨j, _, hj⟩ := hvB
    simp only [f] at hj
    split_ifs at hj
  have hDcard : H.card * t + (N - Λ.card) ≤ D.card := by
    rw [← hAcard, ← hBcard, ← card_union_of_disjoint hAB]
    exact card_le_card (union_subset hA hB)
  -- occurrences of literals in the clauses of `H`
  let O := H.sigma (fun i => cl i)
  have hO : O.card ≤ H.card * t := by
    rw [card_sigma]
    calc ∑ i ∈ H, (cl i).card ≤ ∑ _i ∈ H, t := sum_le_sum (fun i _ => hW i)
      _ = H.card * t := by rw [sum_const, smul_eq_mul]
  obtain ⟨i0, -⟩ := card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one hk)
  let w : Fin N → Bool → Fin q := fun j b =>
    if h : j ∈ Λ then Classical.choose (hwit j h b) else i0
  have hw : ∀ j ∈ Λ, ∀ b, w j b ∈ H ∧ (j, b) ∈ cl (w j b) := by
    intro j hj b
    have e : w j b = Classical.choose (hwit j hj b) := dite_eq_left_of_eq_true (eq_true hj)
    rw [e]
    exact Classical.choose_spec (hwit j hj b)
  have hΛ2 : 2 * Λ.card ≤ O.card := by
    have : (Λ ×ˢ (univ : Finset Bool)).card ≤ O.card := by
      refine card_le_card_of_injOn (fun p => ⟨w p.1 p.2, (p.1, p.2)⟩) ?_ ?_
      · rintro ⟨j, b⟩ hp
        have hj : j ∈ Λ := by simpa using hp
        exact mem_sigma.2 (hw j hj b)
      · rintro ⟨j, b⟩ _ ⟨j', b'⟩ _ h
        simp only [Sigma.mk.injEq] at h
        obtain ⟨-, h2⟩ := h
        have := eq_of_heq h2
        simp_all
    rw [card_product, card_univ, Fintype.card_bool] at this
    linarith
  have hΛ1 : H.card = 1 → Λ.card = 0 := by
    intro h1
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨i0, hi0⟩ := card_eq_one.1 h1
    have hT := hw j hj true
    have hF := hw j hj false
    rw [hi0, mem_singleton] at hT hF
    rw [hT.1] at hT
    rw [hF.1] at hF
    exact hcl i0 j hT.2 hF.2
  have hΛN : Λ.card ≤ N := by
    calc Λ.card ≤ (univ : Finset (Fin N)).card := card_le_card (subset_univ _)
      _ = N := by simp
  rcases Nat.lt_or_ge H.card 2 with hk2 | hk2
  · have h1 : H.card = 1 := by omega
    have := hΛ1 h1
    rw [h1] at hDcard
    omega
  · have hmul : 2 * Λ.card ≤ H.card * t := le_trans hΛ2 hO
    obtain ⟨k', hk'⟩ : ∃ k', H.card = k' + 2 := ⟨H.card - 2, by omega⟩
    rw [hk'] at hmul hDcard
    have e : (k' + 2) * t = k' * t + 2 * t := by ring
    rw [e] at hmul hDcard
    generalize k' * t = a at hmul hDcard
    omega

/-- For such an unsatisfiable formula, an independent dominating set with `t + N` vertices is a
minimum independent dominating set. -/
theorem unsat_optimal_of_card_eq (ht : 0 < t) (hW : ∀ i, (cl i).card ≤ t)
    (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i) (hun : ¬ ∃ τ, Satisfies cl τ)
    {D : Finset (FVertex N q t)} (hcard : D.card = t + N) :
    ∀ C, IsIDS (formulaGraph cl t) C → D.card ≤ C.card := by
  intro C hC
  have := unsat_card_ge cl ht hW hcl hun hC
  omega

end AlmostTree

namespace AlmostTree

/-- Dichotomy at `c√n`: on the formula graph with `c²N²q + 2N` copies of a satisfiable formula,
every independent dominating set is a minimum one, with `N` vertices, or has more than `c√n · N`
vertices, that is, more than `c√n` times the minimum. -/
theorem sqrt_dichotomy (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (cl : Fin q → Finset (Lit N))
    {D : Finset (FVertex N q (sqrtCopies c N q))}
    (hD : IsIDS (formulaGraph cl (sqrtCopies c N q)) D) :
    (D.card = N ∧ ∀ C, IsIDS (formulaGraph cl (sqrtCopies c N q)) C → D.card ≤ C.card) ∨
      (c : ℝ) * Real.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) * N < D.card := by
  have hNt : N < sqrtCopies c N q := by unfold sqrtCopies; omega
  rcases formula_dichotomy cl hNt hD with ⟨h1, -, h2⟩ | h
  · exact Or.inl ⟨h1, h2⟩
  · right
    have h3 := sqrt_bound_lt c N q hq hN
    rw [card_fvertex]
    have h4 : ((sqrtCopies c N q : ℕ) : ℝ) ≤ D.card := by exact_mod_cast h
    exact lt_of_lt_of_le h3 h4

/-- Linear-time configuration on the formula graph with `c²N²q + 2N` copies of a satisfiable formula:
the output is a minimum independent dominating set, or exceeds `c√n` times the minimum. -/
theorem guided_sqrt_outcome (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (cl : Fin q → Finset (Lit N))
    [DecidableEq (FVertex N q (sqrtCopies c N q))] {S : Finset (FVertex N q (sqrtCopies c N q))}
    {Is : List (Finset (FVertex N q (sqrtCopies c N q)))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl (sqrtCopies c N q)) (litSet N q (sqrtCopies c N q))
      Is S) :
    (S.card = N ∧ ∀ C, IsIDS (formulaGraph cl (sqrtCopies c N q)) C → S.card ≤ C.card) ∨
      (c : ℝ) * Real.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) * N < S.card :=
  sqrt_dichotomy c N q hq hN cl h.1

end AlmostTree

namespace AlmostTree.Public

open AlmostTree

theorem choice_isIDS {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M : Finset V)
    (hI : IsIndependent G I) (hD : ForestSol G X I D) (hM : IsCompletion G X I D M) :
    IsIDS G (I ∪ D ∪ M) := by
  exact AlmostTree.choice_isIDS G X I D M hI hD hM

theorem lower_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C D : Finset V)
    (hC : IsIDS G C) (hD : IsMinForestSol G X (C ∩ X) D) : (C ∩ X).card + D.card ≤ C.card := by
  exact AlmostTree.lower_bound G X C D hC hD

theorem choice_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C D M : Finset V)
    (hC : IsIDS G C) (hD : IsMinForestSol G X (C ∩ X) D) (hM : IsCompletion G X (C ∩ X) D M) :
    ((C ∩ X) ∪ D ∪ M).card + (C ∩ X).card ≤ C.card + X.card := by
  exact AlmostTree.choice_card_le G X C D M hC hD hM

theorem exists_choice_of_ids {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X C : Finset V)
    (hC : IsIDS G C) : ∃ D M, IsChoice G X (C ∩ X) D M := by
  exact AlmostTree.exists_choice_of_ids G X C hC

theorem c0_isIDS {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M T : Finset V)
    (h : IsC0Output G X I D M T) : IsIDS G T := by
  exact AlmostTree.c0_isIDS G X I D M T h

theorem c0_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M T C : Finset V)
    (h : IsC0Output G X I D M T) (hC : IsIDS G C) : T.card ≤ C.card + X.card := by
  exact AlmostTree.c0_additive G X I D M T C h hC

theorem c0_lower_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M C : Finset V)
    (h : IsLowerChoice G X I D M) (hC : IsIDS G C) : I.card + D.card ≤ C.card := by
  exact AlmostTree.c0_lower_bound G X I D M C h hC

theorem c0_gap {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M T I0 D0 M0 : Finset V)
    (h : IsC0Output G X I D M T) (h0 : IsLowerChoice G X I0 D0 M0) :
    T.card ≤ (I0.card + D0.card) + X.card := by
  exact AlmostTree.c0_gap G X I D M T I0 D0 M0 h h0

theorem c0_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M T C : Finset V)
    (h : IsC0Output G X I D M T) (hC : IsIDS G C) (hpos : 0 < C.card) :
    (T.card : ℚ) ≤ (1 + (X.card : ℚ) / C.card) * C.card := by
  exact AlmostTree.c0_ratio G X I D M T C h hC hpos

theorem one_plus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M T C : Finset V)
    (ε : ℚ) (h : IsC0Output G X I D M T) (hC : IsIDS G C) (hX : (X.card : ℚ) ≤ ε * C.card) :
    (T.card : ℚ) ≤ (1 + ε) * C.card := by
  exact AlmostTree.one_plus_eps G X I D M T C ε h hC hX

theorem modulator_large_of_not_one_plus_eps {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X I D M T C : Finset V) (ε : ℚ) (h : IsC0Output G X I D M T) (hC : IsIDS G C)
    (hbad : (1 + ε) * (C.card : ℚ) < (T.card : ℚ)) : ε * (C.card : ℚ) < (X.card : ℚ) := by
  exact AlmostTree.modulator_large_of_not_one_plus_eps G X I D M T C ε h hC hbad

theorem one_plus_eps_of_ensemble_choice {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X I D M T0 S C : Finset V) (ε : ℚ) (h : IsC0Output G X I D M T0) (hle : S.card ≤ T0.card)
    (hC : IsIDS G C) (hX : (X.card : ℚ) ≤ ε * C.card) : (S.card : ℚ) ≤ (1 + ε) * C.card := by
  exact AlmostTree.one_plus_eps_of_ensemble_choice G X I D M T0 S C ε h hle hC hX

theorem forest_free {V : Type*} (G : SimpleGraph V) (X I : Finset V) (h : ForestOutside G X) :
    (G.induce {v | Free G X I v}).IsAcyclic := by
  exact AlmostTree.forest_free G X I h

theorem literals_forest {N q t : ℕ} (cl : Fin q → Finset (Lit N)) :
    ForestOutside (formulaGraph cl t) (litSet N q t) := by
  exact AlmostTree.literals_forest cl

theorem card_litSet {N q t : ℕ} : (litSet N q t).card = 2 * N := by
  exact AlmostTree.card_litSet

theorem assign_isIDS {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (τ : Fin N → Bool)
    (hτ : Satisfies cl τ) : IsIDS (formulaGraph cl t) (assignSet q t τ) := by
  exact AlmostTree.assign_isIDS cl τ hτ

theorem card_assignSet {N q t : ℕ} (τ : Fin N → Bool) : (assignSet q t τ).card = N := by
  exact AlmostTree.card_assignSet τ

theorem decode_of_card_lt {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) (hlt : D.card < t) :
    Satisfies cl (readAssign D) := by
  exact AlmostTree.decode_of_card_lt cl ht hD hlt

theorem unsat_card {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    (hun : ¬ ∃ τ, Satisfies cl τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) : t ≤ D.card := by
  exact AlmostTree.unsat_card cl ht hun hD

theorem ratio_decides {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ρ : ℕ) (hρ : ρ * N < t)
    {S : Finset (FVertex N q t)} (hS : IsIDS (formulaGraph cl t) S)
    (hbound : ∀ C : Finset (FVertex N q t), IsIDS (formulaGraph cl t) C → S.card ≤ ρ * C.card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < t := by
  exact AlmostTree.ratio_decides cl ρ hρ hS hbound

theorem additive_decides {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (c : ℕ)
    (hc : N + c * (2 * N) < t) {S : Finset (FVertex N q t)} (hS : IsIDS (formulaGraph cl t) S)
    (hbound : ∀ C : Finset (FVertex N q t), IsIDS (formulaGraph cl t) C →
      S.card ≤ C.card + c * (litSet N q t).card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < t := by
  exact AlmostTree.additive_decides cl c hc hS hbound

theorem c0_decides {N q t : ℕ} [DecidableEq (FVertex N q t)] (cl : Fin q → Finset (Lit N))
    (hN : N < t) {I D M T : Finset (FVertex N q t)}
    (h : IsC0Output (formulaGraph cl t) (litSet N q t) I D M T) :
    (∃ τ, Satisfies cl τ) ↔ T.card ≤ N := by
  exact AlmostTree.c0_decides cl hN h

theorem c0_sqrt_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X I D M T S C : Finset V)
    (s : ℕ) (h : IsC0Output G X I D M T) (hle : S.card ≤ T.card)
    (hone : (∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)
    (hX : X.card ≤ s) (hs : 2 ≤ s) (hC : IsIDS G C) : S.card ≤ s * C.card := by
  exact AlmostTree.c0_sqrt_ratio G X I D M T S C s h hle hone hX hs hC

theorem card_fvertex (N q t : ℕ) : Fintype.card (FVertex N q t) = 2 * N + q * t := by
  exact AlmostTree.card_fvertex N q t

theorem litSet_le_sqrt (c N q : ℕ) (hc : 1 ≤ c) (hq : 2 ≤ q) :
    (litSet N q (sqrtCopies c N q)).card ≤
      Nat.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) := by
  exact AlmostTree.litSet_le_sqrt c N q hc hq

theorem sqrt_decides (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (cl : Fin q → Finset (Lit N))
    {S : Finset (FVertex N q (sqrtCopies c N q))}
    (hS : IsIDS (formulaGraph cl (sqrtCopies c N q)) S)
    (hbound : ∀ C : Finset (FVertex N q (sqrtCopies c N q)),
      IsIDS (formulaGraph cl (sqrtCopies c N q)) C →
      (S.card : ℝ) ≤ c * Real.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) * C.card) :
    (∃ τ, Satisfies cl τ) ↔ S.card < sqrtCopies c N q := by
  exact AlmostTree.sqrt_decides c N q hq hN cl hS hbound

theorem guided_isIDS {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (Is : List (Finset V)) (T : Finset V) (h : IsGuidedOutput G X Is T) : IsIDS G T := by
  exact AlmostTree.guided_isIDS G X Is T h

theorem guided_additive {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (Is : List (Finset V)) (T C : Finset V) (h : IsGuidedOutput G X Is T) (hC : IsIDS G C)
    (hmem : C ∩ X ∈ Is) : T.card ≤ C.card + X.card := by
  exact AlmostTree.guided_additive G X Is T C h hC hmem

theorem guided_sqrt_ratio {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X T S Dopt C : Finset V)
    (Is : List (Finset V)) (s : ℕ) (h : IsGuidedOutput G X Is T) (hle : S.card ≤ T.card)
    (hone : (∃ C1, IsIDS G C1 ∧ C1.card ≤ 1) → S.card ≤ 1)
    (hX : X.card ≤ s) (hs : 2 ≤ s) (hopt : IsIDS G Dopt)
    (hmin : ∀ C', IsIDS G C' → Dopt.card ≤ C'.card) (hmem : Dopt ∩ X ∈ Is) (hC : IsIDS G C) :
    S.card ≤ s * C.card := by
  exact AlmostTree.guided_sqrt_ratio G X T S Dopt C Is s h hle hone hX hs hopt hmin hmem hC

theorem siriaisa_additive {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X S C : Finset V}
    (h : IsSiriaisaOutput G X S) (hC : IsIDS G C) : S.card ≤ C.card + X.card := by
  exact AlmostTree.siriaisa_additive h hC

theorem siriaisa_one_plus_eps {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X S C : Finset V}
    (ε : ℚ) (h : IsSiriaisaOutput G X S) (hC : IsIDS G C) (hX : (X.card : ℚ) ≤ ε * C.card) :
    (S.card : ℚ) ≤ (1 + ε) * C.card := by
  exact AlmostTree.siriaisa_one_plus_eps ε h hC hX

theorem siriaisa_sqrt_ratio {V : Type*} [DecidableEq V] {G : SimpleGraph V} {X S C : Finset V}
    (s : ℕ) (h : IsSiriaisaOutput G X S) (hX : X.card ≤ s) (hs : 2 ≤ s) (hC : IsIDS G C) :
    S.card ≤ s * C.card := by
  exact AlmostTree.siriaisa_sqrt_ratio s h hX hs hC

theorem guided_siriaisa_additive {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X S C : Finset V} {Is : List (Finset V)} (h : IsGuidedSiriaisaOutput G X Is S)
    (hC : IsIDS G C) (hmem : C ∩ X ∈ Is) : S.card ≤ C.card + X.card := by
  exact AlmostTree.guided_siriaisa_additive h hC hmem

theorem guided_siriaisa_sqrt_ratio {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X S Dopt C : Finset V} {Is : List (Finset V)} (s : ℕ) (h : IsGuidedSiriaisaOutput G X Is S)
    (hX : X.card ≤ s) (hs : 2 ≤ s) (hopt : IsIDS G Dopt)
    (hmin : ∀ C', IsIDS G C' → Dopt.card ≤ C'.card) (hmem : Dopt ∩ X ∈ Is) (hC : IsIDS G C) :
    S.card ≤ s * C.card := by
  exact AlmostTree.guided_siriaisa_sqrt_ratio s h hX hs hopt hmin hmem hC

theorem siriaisa_decides {N q t : ℕ} [DecidableEq (FVertex N q t)] (cl : Fin q → Finset (Lit N))
    (hN : N < t) {S : Finset (FVertex N q t)}
    (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) :
    (∃ τ, Satisfies cl τ) ↔ S.card ≤ N := by
  exact AlmostTree.siriaisa_decides cl hN h

theorem guided_siriaisa_formula {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (hN : N < t) {S : Finset (FVertex N q t)}
    {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) :
    (S.card ≤ N → Satisfies cl (readAssign S)) ∧
      (∀ τ, Satisfies cl τ → assignSet q t τ ∈ Is → S.card ≤ N) := by
  exact AlmostTree.guided_siriaisa_formula cl hN h

theorem siriaisa_certificate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X S I0 D0 M0 : Finset V} (h : IsSiriaisaOutput G X S) (h0 : IsLowerChoice G X I0 D0 M0) :
    (∀ C, IsIDS G C → I0.card + D0.card ≤ C.card) ∧
      I0.card + D0.card ≤ S.card ∧ S.card ≤ I0.card + D0.card + X.card := by
  exact AlmostTree.siriaisa_certificate h h0

theorem siriaisa_certified_ratio {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X S I0 D0 M0 C : Finset V} (h : IsSiriaisaOutput G X S) (h0 : IsLowerChoice G X I0 D0 M0)
    (hL : 0 < I0.card + D0.card) (hC : IsIDS G C) :
    (S.card : ℚ) ≤ (1 + (X.card : ℚ) / (I0.card + D0.card)) * C.card := by
  exact AlmostTree.siriaisa_certified_ratio h h0 hL hC

theorem siriaisa_optimal_of_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X S I0 D0 M0 : Finset V} (h : IsSiriaisaOutput G X S) (h0 : IsLowerChoice G X I0 D0 M0)
    (heq : S.card = I0.card + D0.card) : ∀ C, IsIDS G C → S.card ≤ C.card := by
  exact AlmostTree.siriaisa_optimal_of_eq h h0 heq

theorem siriaisa_forest {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (h : IsSiriaisaOutput G ∅ S) : ∀ C, IsIDS G C → S.card ≤ C.card := by
  exact AlmostTree.siriaisa_forest h

theorem ids_card_ge {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (hN : N < t)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) : N ≤ D.card := by
  exact AlmostTree.ids_card_ge cl hN hD

theorem siriaisa_formula_optimal {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (hN : N < t) {S : Finset (FVertex N q t)}
    (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) (hsat : ∃ τ, Satisfies cl τ) :
    S.card = N ∧ ∀ C, IsIDS (formulaGraph cl t) C → S.card ≤ C.card := by
  exact AlmostTree.siriaisa_formula_optimal cl hN h hsat

theorem card_le_of_no_clause {N q t : ℕ} (cl : Fin q → Finset (Lit N)) {D : Finset (FVertex N q t)}
    (hD : IsIndependent (formulaGraph cl t) D) (hno : ∀ c, Sum.inr c ∉ D) : D.card ≤ N := by
  exact AlmostTree.card_le_of_no_clause cl hD hno

theorem formula_dichotomy {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (hN : N < t)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) :
    (D.card = N ∧ Satisfies cl (readAssign D) ∧ ∀ C, IsIDS (formulaGraph cl t) C → D.card ≤ C.card)
      ∨ t ≤ D.card := by
  exact AlmostTree.formula_dichotomy cl hN hD

theorem formula_card_eq_optimal {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (hN : N < t)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card = N) :
    Satisfies cl (readAssign D) ∧ ∀ C, IsIDS (formulaGraph cl t) C → D.card ≤ C.card := by
  exact AlmostTree.formula_card_eq_optimal cl hN hD hcard

theorem sqrt_dichotomy (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (cl : Fin q → Finset (Lit N))
    {D : Finset (FVertex N q (sqrtCopies c N q))}
    (hD : IsIDS (formulaGraph cl (sqrtCopies c N q)) D) :
    (D.card = N ∧ ∀ C, IsIDS (formulaGraph cl (sqrtCopies c N q)) C → D.card ≤ C.card) ∨
      (c : ℝ) * Real.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) * N < D.card := by
  exact AlmostTree.sqrt_dichotomy c N q hq hN cl hD

theorem formula_eq_assignSet {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (hN : N < t)
    {D : Finset (FVertex N q t)} (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card = N) :
    D = assignSet q t (readAssign D) := by
  exact AlmostTree.formula_eq_assignSet cl hN hD hcard

theorem formula_unique {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (hN : N < t) (τ : Fin N → Bool)
    (huniq : ∀ τ', Satisfies cl τ' → τ' = τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) (hcard : D.card = N) : D = assignSet q t τ := by
  exact AlmostTree.formula_unique cl hN τ huniq hD hcard

theorem siriaisa_unique_planted {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (hN : N < t) (τ : Fin N → Bool) (hτ : Satisfies cl τ)
    (huniq : ∀ τ', Satisfies cl τ' → τ' = τ) {S : Finset (FVertex N q t)}
    (h : IsSiriaisaOutput (formulaGraph cl t) (litSet N q t) S) : S = assignSet q t τ := by
  exact AlmostTree.siriaisa_unique_planted cl hN τ hτ huniq h

theorem guided_formula_outcome {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (hN : N < t) {S : Finset (FVertex N q t)}
    {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) :
    (S.card = N ∧ Satisfies cl (readAssign S) ∧
      ∀ C, IsIDS (formulaGraph cl t) C → S.card ≤ C.card) ∨ t ≤ S.card := by
  exact AlmostTree.guided_formula_outcome cl hN h

theorem guided_unique_planted {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (hN : N < t) (τ : Fin N → Bool) (hτ : Satisfies cl τ)
    (huniq : ∀ τ', Satisfies cl τ' → τ' = τ) {S : Finset (FVertex N q t)}
    {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S)
    (hmem : assignSet q t τ ∈ Is) : S = assignSet q t τ := by
  exact AlmostTree.guided_unique_planted cl hN τ hτ huniq h hmem

theorem guided_miss_of_large {N q t : ℕ} [DecidableEq (FVertex N q t)]
    (cl : Fin q → Finset (Lit N)) (hN : N < t) {S : Finset (FVertex N q t)}
    {Is : List (Finset (FVertex N q t))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl t) (litSet N q t) Is S) (hS : t ≤ S.card)
    (τ : Fin N → Bool) (hτ : Satisfies cl τ) : assignSet q t τ ∉ Is := by
  exact AlmostTree.guided_miss_of_large cl hN h hS τ hτ

theorem guided_sqrt_outcome (c N q : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (cl : Fin q → Finset (Lit N))
    [DecidableEq (FVertex N q (sqrtCopies c N q))] {S : Finset (FVertex N q (sqrtCopies c N q))}
    {Is : List (Finset (FVertex N q (sqrtCopies c N q)))}
    (h : IsGuidedSiriaisaOutput (formulaGraph cl (sqrtCopies c N q)) (litSet N q (sqrtCopies c N q))
      Is S) :
    (S.card = N ∧ ∀ C, IsIDS (formulaGraph cl (sqrtCopies c N q)) C → S.card ≤ C.card) ∨
      (c : ℝ) * Real.sqrt (Fintype.card (FVertex N q (sqrtCopies c N q))) * N < S.card := by
  exact AlmostTree.guided_sqrt_outcome c N q hq hN cl h

theorem unsat_card_ge {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    (hW : ∀ i, (cl i).card ≤ t) (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    (hun : ¬ ∃ τ, Satisfies cl τ) {D : Finset (FVertex N q t)}
    (hD : IsIDS (formulaGraph cl t) D) : t + N ≤ D.card := by
  exact AlmostTree.unsat_card_ge cl ht hW hcl hun hD

theorem unsat_optimal_of_card_eq {N q t : ℕ} (cl : Fin q → Finset (Lit N)) (ht : 0 < t)
    (hW : ∀ i, (cl i).card ≤ t) (hcl : ∀ i j, (j, true) ∈ cl i → (j, false) ∉ cl i)
    (hun : ¬ ∃ τ, Satisfies cl τ) {D : Finset (FVertex N q t)} (hcard : D.card = t + N) :
    ∀ C, IsIDS (formulaGraph cl t) C → D.card ≤ C.card := by
  exact AlmostTree.unsat_optimal_of_card_eq cl ht hW hcl hun hcard

end AlmostTree.Public
