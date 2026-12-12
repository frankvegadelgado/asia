module

public import AlmostTree

public section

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
