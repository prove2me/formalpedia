-- Prove2me | Theorems.hex_e9.hex_bb.Thm_Nonadditivity_Enumerator_two_information_sets
-- name    : Nonadditivity.Enumerator.two_information_sets
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:46.537335+00:00
-- url     : https://prove2.me/theorems/e9bb7f1d-ba91-5fbf-86f9-3d71a85dfee4
-- title:
--   Weighted count when two disjoint information sets of the same size exist
-- statement:
--   Weighted count when two disjoint information sets of the same size exist.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Enumerator.lean#L41-L62

import Definitions.hex_7a.hex_94.Def_CapacityGap_Enumerator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Hamming weight enumerators with two disjoint information sets

In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
Restriction to either of two disjoint coordinate bases parametrizes the code.
We construct the two information sets using opposite echelon orders. The
weighted counting argument also applies to nonlinear codes with these bijections.
-/

open Nonadditivity
open Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]

theorem Nonadditivity.Enumerator.two_information_sets (c : M → ι → α) (A B : Finset ι) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (g : α → ℝ) (hg0 : ∀ a, 0 ≤ g a) (hg1 : ∀ a, g a ≤ 1) :
    (∑ m, ∏ i, g (c m i)) ≤ (∑ a, g a ^ 2) ^ A.card := by sorry
