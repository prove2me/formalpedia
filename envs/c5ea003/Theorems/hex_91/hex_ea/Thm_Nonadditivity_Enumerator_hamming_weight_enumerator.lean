-- Prove2me | Theorems.hex_91.hex_ea.Thm_Nonadditivity_Enumerator_hamming_weight_enumerator
-- name    : Nonadditivity.Enumerator.hamming_weight_enumerator
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:30.693685+00:00
-- url     : https://prove2.me/theorems/91eae170-4490-573a-996f-ed2a8e4ceb5f
-- title:
--   Hamming weight enumerator of the rows of a length-`2*b` moment word
-- statement:
--   Hamming weight enumerator of the rows of a length-`2*b` moment word.
--   Every codeword is counted once, including the zero word when present.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Enumerator.lean#L64-L98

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

theorem Nonadditivity.Enumerator.hamming_weight_enumerator {b : ℕ} [Zero α] [DecidableEq α]
    (c : M → Fin (2 * b) → α) (A B : Finset (Fin (2 * b))) (hdis : Disjoint A B)
    (hcard : A.card = B.card)
    (hA : Function.Bijective (fun m (i : A) => c m i))
    (hB : Function.Bijective (fun m (i : B) => c m i))
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ m, z ^ (Finset.univ.filter (fun i => c m i ≠ 0)).card) ≤
      (1 + ((Fintype.card α : ℝ) - 1) * z ^ 2) ^ b := by sorry
