# Formalization notes

This document states what the Lean development proves, what it takes from the literature, and what it does not touch.

## Setting

`G` is a simple graph on a vertex type with decidable equality, `X` a finset of vertices, and sets are finsets. `IsIndependent G S` says that no two vertices of `S` are adjacent, `IsDominating G S` that every vertex lies in `S` or has a neighbour in `S`, and `IsIDS G S` that `S` is an independent dominating set. `ForestOutside G X` says that the subgraph of `G` induced on the vertices outside `X` is acyclic.

## The choice at an independent set `I ⊆ X`

* `AlmostTree.Free G X I v`: `v ∉ X` and `v` has no neighbour in `I`.
* `AlmostTree.ForestSol G X I D`: `D` consists of `Free` vertices, is independent, and dominates every `Free` vertex; `IsMinForestSol` adds that no solution is smaller. On a forest, this is what the tree dynamic program computes.
* `AlmostTree.Pending G X I D x`: `x ∈ X`, `x ∉ I`, and `x` has no neighbour in `I ∪ D`. `IsCompletion G X I D M` says that `M` is an independent set of pending vertices that dominates every pending vertex.
* `AlmostTree.IsChoice G X I D M`: `I` independent, `I ⊆ X`, `IsMinForestSol` and `IsCompletion`.

## Results (`AlmostTree.Modulator`)

* `choice_isIDS`: `I ∪ D ∪ M` is an independent dominating set of `G` whenever `I` is independent, `D` is a `ForestSol` and `M` a completion.
* `forestSol_of_ids`: for an independent dominating set `C`, `C \ X` is a `ForestSol` for `I = C ∩ X`. `exists_minForestSol` and `exists_completion` give the minimum solution and the completion.
* `lower_bound`: `|C ∩ X| + |D| ≤ |C|` for the minimum `D` at `I = C ∩ X`.
* `choice_card_le`: `|I ∪ D ∪ M| + |I| ≤ |C| + |X|` at `I = C ∩ X`.

## The certified candidate `c0` (`AlmostTree.C0`)

* `IsC0Output G X I D M T`: `(I, D, M)` is a choice, `T = I ∪ D ∪ M`, and `|T|` is at most `|I' ∪ D' ∪ M'|` for every choice. `IsLowerChoice` minimises `|I| + |D|` instead.
* `c0_isIDS`: the output is an independent dominating set of `G`.
* `exists_choice_of_ids`: every independent dominating set `C` gives a choice at `C ∩ X`.
* `c0_additive`: `|T| ≤ |C| + |X|` for every independent dominating set `C`.
* `c0_lower_bound`: `|I| + |D| ≤ |C|` for a choice minimising it; `c0_gap`: `|T| ≤ (|I0| + |D0|) + |X|`.
* `c0_ratio`: `|T| ≤ (1 + |X|/|C|)|C|`. `one_plus_eps`: `|X| ≤ ε|C|` gives `|T| ≤ (1 + ε)|C|`. `modulator_large_of_not_one_plus_eps` is its contrapositive.
* `one_plus_eps_of_ensemble_choice`: a set no larger than the output of `c0` satisfies the same bound.
* `forest_free`: when `ForestOutside G X`, the subgraph induced on the `Free` vertices is acyclic.

## Formula graphs (`AlmostTree.Formula`)

A formula has `q` clauses `cl i : Finset (Fin N × Bool)` (`(j, true)` is `x_j`, `(j, false)` is `¬x_j`). `formulaGraph cl t` has the vertices `Sum.inl ℓ` (literals) and `Sum.inr (i, r)` (copy `r` of clause `i`, `r : Fin t`); `FormulaRel` joins the two literals of a variable and every copy of a clause to its literals. `Satisfies cl τ`: every clause has a literal `(j, b)` with `τ j = b`. `litSet` is the set of literal vertices, `assignSet q t τ` the literal vertices made true by `τ`, and `readAssign D` makes `x_j` true when `Sum.inl (j, true) ∈ D`.

* `literals_forest`, `card_litSet`: the literal vertices form a feedback vertex set with `2N` vertices.
* `assign_isIDS`, `card_assignSet`: a satisfying assignment is an independent dominating set with `N` vertices.
* `clause_copies`, `card_ge_of_clause`: an independent dominating set with one copy of a clause has all `t` copies.
* `decode`, `decode_of_card_lt`: an independent dominating set with no clause vertex, in particular one with fewer than `t` vertices (`0 < t`), gives a satisfying assignment `readAssign D`. `unsat_card`: an unsatisfiable formula forces at least `t` vertices.
* `ratio_decides`: if `S` is within a factor `ρ` of every independent dominating set and `ρN < t`, then the formula is satisfiable exactly when `|S| < t`. `additive_decides`: the same with `|S| ≤ |C| + c|X|`, `X` the literal vertices, and `N + c(2N) < t`.
* `assign_choice`, `c0_decides`: at `I = assignSet τ` the choice is `(I, ∅, ∅)`, so for `N < t` the output of `c0` with the modulator `litSet` has at most `N` vertices exactly when the formula is satisfiable.

## Graphs with a feedback vertex set of `⌊√n⌋` vertices (`AlmostTree.Sqrt`)

* `card_fvertex`: the formula graph has `2N + qt` vertices. `sqrtCopies c N q = c²N²q + 2N`.
* `sqrt_gap`, `sqrt_bound_lt`: for `q, N ≥ 1`, `c²N² n < t²`, hence `c√n · N < t`.
* `litSet_le_sqrt`: for `c ≥ 1` and `q ≥ 2`, the literal vertices number at most `⌊√n⌋` (`Nat.sqrt`).
* `sqrt_decides`: if `S` is an independent dominating set within `c√n` of every independent dominating set, the formula is satisfiable exactly when `|S| < t`.
* `card_eq_zero_of_dominating_empty`, `c0_sqrt_ratio`: if `|S| ≤ |T|` for the output `T` of `c0`, `|X| ≤ s` with `s ≥ 2`, and `|S| ≤ 1` whenever some independent dominating set has at most one vertex, then `|S| ≤ s|C|` for every independent dominating set `C`.

* `IsGuidedOutput G X Is T`: `T` is the smallest `I ∪ D ∪ M` over the choices with `I` in the list `Is` (the guided choices of Siriaisa). `guided_isIDS`, `guided_additive` (`|T| ≤ |C| + |X|` when `C ∩ X ∈ Is`) and `guided_sqrt_ratio` (ratio `s` when `|X| ≤ s`, `s ≥ 2`, and `D* ∩ X ∈ Is` for a minimum `D*`).

## The output of Siriaisa (`AlmostTree.Siriaisa`)

* `IsSiriaisaOutput G X S`: `S` is an independent dominating set, `|S| ≤ |T|` for an output `T` of `c0` (`IsC0Output`), and `|S| ≤ 1` whenever some independent dominating set has at most one vertex. These are the properties of `c18` used: it is no larger than `c0` and than `c3`. `IsGuidedSiriaisaOutput G X Is S`: the same with an `IsGuidedOutput` in place of `c0`.
* `siriaisa_additive`, `siriaisa_one_plus_eps`, `siriaisa_sqrt_ratio`: `|S| ≤ |C| + |X|`, the `1 + ε` form, and `|S| ≤ s|C|` for `|X| ≤ s`, `s ≥ 2`.
* `guided_siriaisa_additive`, `guided_siriaisa_sqrt_ratio`: the same for the linear-time configuration, when `C ∩ X`, respectively `D* ∩ X` for a minimum `D*`, is a guided choice.
* `siriaisa_decides`: on a formula graph with `N < t` and the literal vertices as the modulator, `|S| ≤ N` exactly when the formula is satisfiable. `guided_siriaisa_formula`: in the linear-time configuration, `|S| ≤ N` gives the satisfying assignment `readAssign S`, and `|S| ≤ N` holds when `assignSet τ` is a guided choice for a satisfying `τ`.

* `siriaisa_certificate`: for a choice `(I0, D0, M0)` minimising `|I| + |D|` (`IsLowerChoice`), `L = |I0| + |D0|` satisfies `L ≤ |C|` for every independent dominating set `C`, and `L ≤ |S| ≤ L + |X|`. `siriaisa_certified_ratio`: `|S| ≤ (1 + |X|/L)|C|` for `L > 0`. `siriaisa_optimal_of_eq`: `|S| = L` gives `|S| ≤ |C|` for every `C`. `siriaisa_forest`: with `X = ∅`, `|S| ≤ |C|` for every `C`.
* `ids_card_ge`: on a formula graph with `N < t` every independent dominating set has at least `N` vertices. `siriaisa_formula_optimal`: on a satisfiable formula, `|S| = N` and `S` is minimum.

* `card_le_of_no_clause`: an independent set of literal vertices has at most `N` vertices. `formula_dichotomy`: for `N < t`, an independent dominating set has `N` vertices (a satisfying assignment and a minimum one) or at least `t`. `formula_card_eq_optimal`, `formula_eq_assignSet` (`D = assignSet (readAssign D)`), `formula_unique` (with a unique satisfying assignment `τ`, `D = assignSet τ`), `sqrt_dichotomy` (with `sqrtCopies c N q` copies, the second case exceeds `c√n · N`).

* `siriaisa_unique_planted`: with a unique satisfying assignment `τ`, the output with the enumeration is `assignSet τ`. `guided_formula_outcome`: the linear-time output has `N` vertices (a satisfying assignment, minimum) or at least `t`. `guided_unique_planted`: with a unique `τ` and `assignSet τ` a guided choice, the linear-time output is `assignSet τ`. `guided_miss_of_large`: a linear-time output with at least `t` vertices excludes every `assignSet τ`, `τ` satisfying, from the guided choices. `guided_sqrt_outcome`: with `sqrtCopies c N q` copies, the linear-time output is minimum or exceeds `c√n · N`.

* `unsat_card_ge`: for `0 < t`, clauses of at most `t` literals that never hold both literals of a variable, and an unsatisfiable formula, every independent dominating set has at least `t + N` vertices (the clause copies of the clauses it meets, and one literal vertex for every variable except those counted by two literal occurrences in those clauses). `unsat_optimal_of_card_eq`: then a set with `t + N` vertices is minimum.

## Not formalized

* The tree dynamic program, the feedback vertex set computation of Siriaisa and the running time of `c0`: `O(2^k (n + m))` with `k = 8`, hence linear.
* The polynomial-time reductions behind the hardness results: within `n^(δ(1-ε))` with a feedback vertex set of at most `n^δ` vertices (Halldórsson's bound and a disjoint star), within `n^(1-ε)` with a given feedback vertex set of at most `2n^ε` vertices and within `i(G) + c|X|` (the formula graphs; their combinatorial core is `ratio_decides` and `additive_decides`).
* The subexponential satisfiability algorithms reported by OpenAI and Anthropic and Proposition `prop:subexp` that uses them; the computed data.

## Checks

`lake build` and the Comparator run (`scripts/verify-comparator.sh`) judge `Solution.lean` against `Challenge.lean`: 55 statements, axioms `propext`, `Classical.choice`, `Quot.sound`.
