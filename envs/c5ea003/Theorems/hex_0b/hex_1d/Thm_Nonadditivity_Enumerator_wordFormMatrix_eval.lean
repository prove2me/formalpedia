-- Prove2me | Theorems.hex_0b.hex_1d.Thm_Nonadditivity_Enumerator_wordFormMatrix_eval
-- name    : Nonadditivity.Enumerator.wordFormMatrix_eval
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:16:51.891795+00:00
-- url     : https://prove2.me/theorems/0b1dcbd7-6708-5978-ad1f-5dd8dd1f546e
-- title:
--   The matrix pairing is the ordered alternating phase in the Weyl trace expansion
-- statement:
--   The matrix pairing is the ordered alternating phase in the Weyl trace expansion.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Enumerator.lean#L109-L127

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










variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

theorem Nonadditivity.Enumerator.wordFormMatrix_eval (x y : ι → K) :
    (wordFormMatrix ι K).toBilin' x y =
      ∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0 := by sorry
