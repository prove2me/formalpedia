-- Prove2me | Definitions.hex_7a.hex_94.Def_CapacityGap_Enumerator
-- name    : CapacityGap_Enumerator
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:28.177652+00:00
-- url     : https://prove2.me/theorems/7a947baa-e3e1-5b48-b29c-b135d0f01ec6
-- title:
--   Hamming weight enumerators with two disjoint information sets
-- statement:
--   In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
--   Restriction to either of two disjoint coordinate bases parametrizes the code.
--   We construct the two information sets using opposite echelon orders. The
--   weighted counting argument also applies to nonlinear codes with these bijections.
--
--   Coefficients of the alternating form in an ordered moment word. The possible leading positions of a nonzero codeword. The rank-one correction to the signed word matrix is unit upper triangular.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/Enumerator.lean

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

namespace Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]







section Isotropic
noncomputable section

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

/-- Coefficients of the alternating form in an ordered moment word. -/
def wordFormMatrix (ι K : Type*) [LinearOrder ι] [Field K] : Matrix ι ι K :=
  Matrix.of (fun i j => if i < j then 1 else if j < i then -1 else 0)





/-- The possible leading positions of a nonzero codeword. -/
 def pivotPositions (M : Submodule K (ι → K)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : M, x.val i ≠ 0 ∧ ∀ j < i, x.val j = 0)



 def pivotRestriction (M : Submodule K (ι → K)) : M →ₗ[K] (Nonadditivity.Enumerator.pivotPositions M → K) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl





/-- The rank-one correction to the signed word matrix is unit upper triangular. -/
 def wordUpper (ι K : Type*) [LinearOrder ι] [Field K] : Matrix ι ι K :=
  wordFormMatrix ι K + Matrix.of (fun _ _ => 1)









end
end Isotropic
end Nonadditivity.Enumerator


