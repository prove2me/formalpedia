-- Prove2me | solution 1 for B3Free.La_lt_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T02:23:37.886574+00:00
-- url     : https://prove2.me/submissions/63e7f8c1-1dc1-4cd1-b45f-8ee84bc9a1a1

-- Sol generated from Bridges/B3FreeFamilies.lean
import Mathlib
import Definitions.hex_58.hex_c6.Def_Bridges_B3FreeFamilies
import Theorems.hex_90.hex_4d.Thm_B3Free_IsStrongCopy_isWeakCopy
import Theorems.hex_b0.hex_20.Thm_B3Free_exists_strongCopy_layers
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
theorem solution{d : ℕ} (h : d ≤ Fintype.card α) : La α (BoolLat d) < 2 ^ Fintype.card α := by
  classical
  have huniv : ¬ WeakFree (Finset.univ : Finset (Finset α)) (BoolLat d) := by
    obtain ⟨ι, hι, -⟩ := exists_strongCopy_layers (α := α) (a := 0) (d := d) (by simpa using h)
    exact fun hfree => hfree ⟨ι, hι.isWeakCopy, fun X => Finset.mem_univ _⟩
  have hcard : (Finset.univ : Finset (Finset α)).card = 2 ^ Fintype.card α := by
    simp [Finset.card_univ]
  have hle : La α (BoolLat d) ≤ 2 ^ Fintype.card α - 1 := by
    refine Finset.sup_le fun F hF => ?_
    rw [Finset.mem_filter] at hF
    have hne : F ≠ Finset.univ := fun hEq => huniv (hEq ▸ hF.2)
    exact Nat.le_pred_of_lt (hcard ▸ Finset.card_lt_card
      (lt_of_le_of_ne (Finset.subset_univ F) hne))
  have hpos : 0 < 2 ^ Fintype.card α := pow_pos (by norm_num) _
  omega
