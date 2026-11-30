-- Prove2me | solution 1 for B3Free.isStrongCopy_union_image
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T07:22:09.12292+00:00
-- url     : https://prove2.me/submissions/0ee3c185-5101-494f-8090-29ae8863a7d7

-- Sol generated from Bridges/B3FreeFamilies.lean
import Mathlib
import Definitions.hex_58.hex_c6.Def_Bridges_B3FreeFamilies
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

omit [Fintype α] in
private theorem mem_union_image_iff (hf : Function.Injective f) (hdisj : ∀ i, f i ∉ s)
    (X : BoolLat d) (i : Fin d) : f i ∈ s ∪ X.image f ↔ i ∈ X := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hs | ⟨j, hj, hji⟩)
    · exact absurd hs (hdisj i)
    · exact hf hji ▸ hj
  · exact fun hi => Or.inr ⟨i, hi, rfl⟩

omit [Fintype α] in
private theorem union_image_subset_iff (hf : Function.Injective f) (hdisj : ∀ i, f i ∉ s)
    (X Y : BoolLat d) : s ∪ X.image f ⊆ s ∪ Y.image f ↔ X ⊆ Y := by
  constructor
  · intro h i hi
    have : f i ∈ s ∪ X.image f := (mem_union_image_iff s f hf hdisj X i).2 hi
    exact (mem_union_image_iff s f hf hdisj Y i).1 (h this)
  · intro h A hA
    rcases Finset.mem_union.1 hA with hA | hA
    · exact Finset.mem_union_left _ hA
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem f (h hi))







/-! ## The extremal functions `La` and `La*` -/








/-! ## Sperner's theorem: the case `d = 1` -/






/-! ## Monotonicity in the poset, and general bounds -/







/-! ## The case `d = 3`: the setting of the paper -/






/-! ## An exact value: ground set of size exactly `d` -/







open B3Free in
omit [Fintype α] in
theorem solution(hf : Function.Injective f) (hdisj : ∀ i, f i ∉ s) :
    IsStrongCopy (fun X : BoolLat d => s ∪ X.image f) := by
  constructor
  · intro X Y hXY
    apply Finset.Subset.antisymm
    · exact (union_image_subset_iff s f hf hdisj X Y).1 (le_of_eq hXY)
    · exact (union_image_subset_iff s f hf hdisj Y X).1 (le_of_eq hXY.symm)
  · intro X Y
    rw [Finset.ssubset_iff_subset_ne, Finset.lt_iff_ssubset, Finset.ssubset_iff_subset_ne]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(union_image_subset_iff s f hf hdisj X Y).1 h1, ?_⟩
      rintro rfl
      exact h2 rfl
    · rintro ⟨h1, h2⟩
      refine ⟨(union_image_subset_iff s f hf hdisj X Y).2 h1, ?_⟩
      intro hEq
      apply h2
      apply Finset.Subset.antisymm h1
      exact (union_image_subset_iff s f hf hdisj Y X).1 (le_of_eq hEq.symm)
