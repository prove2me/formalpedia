-- Prove2me | solution 1 for B3Free.weakFree_boolLatOne_iff
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T02:22:03.735123+00:00
-- url     : https://prove2.me/submissions/62a0b692-a30b-4f9c-a8d4-69b099b74400

-- Sol generated from Bridges/B3FreeFamilies.lean
import Mathlib
import Definitions.hex_58.hex_c6.Def_Bridges_B3FreeFamilies
import Theorems.hex_21.hex_b8.Thm_B3Free_boolLatOne_eq
import Theorems.hex_7b.hex_ed.Thm_B3Free_empty_lt_univ_boolLatOne
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Weak and strong `P`-free families and the layer number `e(P)`

This file formalizes the basic framework surrounding the paper
*On the maximum size of `B_3`-free families*, and proves the exact value of the
"number of free consecutive layers" invariant for the Boolean lattice posets `B_d`.

## Framework

Following the paper, a family `𝒢` of sets is a **weak copy** of a poset `P` if
there is a bijection `ι : P → 𝒢` with `ι p ⊂ ι q` whenever `p < q`, and a
**strong copy** if moreover `ι p ⊂ ι q` holds *only* when `p < q`.  A family is
weak (strong) `P`-free if it contains no weak (strong) copy of `P`.
`La(n, P)` (`La*(n, P)`) is the maximum size of a weak (strong) `P`-free family
in `2^[n]`.

The poset `B_d` is the Boolean lattice on `d` atoms, formalized here as
`Finset (Fin d)` with the inclusion order (`BoolLat d`).

## Main results

* `layers_weakFree` — any `d` consecutive layers of `2^[n]` are weak `B_d`-free;
  hence `e(B_d) ≥ d` and `La(n, B_d) ≥ ∑ᵢ C(n, i)` over `d` consecutive layers
  (`sum_choose_le_La`).
* `exists_strongCopy_layers` — any `d + 1` consecutive layers of `2^[n]`
  (with enough room, `a + d ≤ n`) contain a *strong* copy of `B_d`.
* `weakFree_layers_iff`, `strongFree_layers_iff` — combining the two: `k`
  consecutive layers are weak (strong) `B_d`-free **iff** `k ≤ d`.  This is the
  statement `e(B_d) = e*(B_d) = d`.
* `La_boolLatOne_eq` — **Sperner's theorem in this language**: `La(n, B_1)` is
  exactly `C(n, ⌊n/2⌋)`, i.e. for `d = 1` the layer construction is optimal and
  no `ε`-improvement is possible.  (The content of the paper is that for `d = 3`,
  in contrast, a positive `ε`-improvement does exist.)
* `La_mono_of_strictMono`, `La_boolLat_mono` — `La` is monotone along strictly
  monotone injections of posets, in particular `La(n, B_d) ≤ La(n, B_(d+1))`.
* `mul_choose_le_La`, `three_mul_choose_le_La_boolLat3` — quantitative forms of the
  layer bound, e.g. `3 · C(n, ⌊n/2⌋ - 2) ≤ La(n, B_3)`.
* `La_lt_two_pow`, `La_boolLat_eq_of_card_eq`, `La_boolLat3_fin3` — `La(n, B_d) < 2^n`
  for `d ≤ n`, with the exact values `La(d, B_d) = 2^d - 1` and `La(3, B_3) = 7`.
* `LaStar_boolLat_eq_of_card_eq`, `La_eq_LaStar_of_card_eq` — the same exact value for the
  strong extremal function, so `La(d, B_d) = La*(d, B_d) = 2^d - 1`.

Maximality of the layer construction, the exact value `La(d+1, B_d) = 2^(d+1) - 2`, and the
general upper bound `La(n, B_d) ≤ (2^d - 1)·C(n, ⌊n/2⌋)` are proved in
`Catalog/Bridges/B3FreeFamiliesBounds.lean`.
-/


open B3Free

open Finset

/-! ## Weak and strong copies -/

variable {α : Type*}









/-! ## Layers of the Boolean lattice -/

variable [DecidableEq α] [Fintype α]





/-! ## The Boolean lattice poset `B_d` -/




/-! ## Strong copies inside `d + 1` layers -/


variable {d : ℕ} (s : Finset α) (f : Fin d → α)









/-! ## The extremal functions `La` and `La*` -/








/-! ## Sperner's theorem: the case `d = 1` -/






/-! ## Monotonicity in the poset, and general bounds -/







/-! ## The case `d = 3`: the setting of the paper -/






/-! ## An exact value: ground set of size exactly `d` -/







open B3Free in
omit [DecidableEq α] [Fintype α] in
theorem solution{F : Finset (Finset α)} :
    WeakFree F (BoolLat 1) ↔ IsAntichain (· ⊆ ·) (F : Set (Finset α)) := by
  classical
  constructor
  · intro hfree A hA B hB hne hAB
    refine hfree ⟨fun X => if X = ∅ then A else B, ⟨?_, ?_⟩, ?_⟩
    · intro X Y hXY
      rcases boolLatOne_eq (X := X) with rfl | rfl <;>
        rcases boolLatOne_eq (X := Y) with rfl | rfl <;> simp_all
    · intro p q hpq
      rcases boolLatOne_eq (X := p) with rfl | rfl
      · rcases boolLatOne_eq (X := q) with rfl | rfl
        · exact absurd hpq (lt_irrefl _)
        · simpa [Finset.univ_eq_empty_iff, Finset.ssubset_iff_subset_ne] using
            ⟨hAB, hne⟩
      · exact absurd (lt_of_lt_of_le hpq (Finset.subset_univ q)) (lt_irrefl _)
    · intro p
      rcases boolLatOne_eq (X := p) with rfl | rfl
      · simpa using hA
      · simpa [Finset.univ_eq_empty_iff] using hB
  · rintro hanti ⟨ι, ⟨hinj, hmono⟩, hmem⟩
    have hlt : ι ∅ ⊂ ι Finset.univ := hmono _ _ empty_lt_univ_boolLatOne
    exact hanti (hmem ∅) (hmem Finset.univ) (fun hEq => absurd hEq hlt.ne) hlt.subset
