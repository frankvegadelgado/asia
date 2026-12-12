module

public import AlmostTree.Sqrt

@[expose] public section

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
