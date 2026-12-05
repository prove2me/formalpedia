-- Prove2me | Definitions.hex_ce.hex_5c.Def_CapacityGap_AlternatingMatrix
-- name    : CapacityGap_AlternatingMatrix
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:55:08.253915+00:00
-- url     : https://prove2.me/theorems/ce5c626d-097b-579d-88ed-8222ded42c82
-- title:
--   Matrices in independent upper coordinates for alternating forms
-- statement:
--   Matrices in independent upper coordinates for alternating forms.
--
--   Matrix of an alternating form in independent upper-triangular coordinates. Any reindexing of both coordinates by the same map preserves alternation.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/AlternatingMatrix.lean

import Definitions.hex_48.hex_ff.Def_CapacityGap_RandomForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! Matrices in independent upper coordinates for alternating forms. -/
namespace Nonadditivity.ChartCore
open Finset RandomForm
variable {K : Type*} [Field K]

/-- Matrix of an alternating form in independent upper-triangular coordinates. -/
def matrix {ι : Type*} [LinearOrder ι] (J : UpperPairs ι → K) : Matrix ι ι K :=
  fun i j => if h : i < j then J ⟨(i,j),h⟩ else if h : j < i then -J ⟨(j,i),h⟩ else 0

theorem entry_skew {ι : Type*} [LinearOrder ι] (J : UpperPairs ι → K) (i j : ι) :
    matrix J j i = -matrix J i j := by
  rcases lt_trichotomy i j with h|h|h
  · simp [matrix,h,h.not_gt]
  · simp [matrix,h]
  · simp [matrix,h,h.not_gt]

/-- Any reindexing of both coordinates by the same map preserves alternation. -/
theorem submatrix_isAlt {ι α : Type*} [LinearOrder ι] [Fintype α] [DecidableEq α] (J : UpperPairs ι → K)
    (f : α → ι) (h2 : (2:K) ≠ 0) : ((matrix J).submatrix f f).toBilin'.IsAlt := by
  intro v
  let t (i j : α) := v i * matrix J (f i) (f j) * v j
  have ht (i j : α) : t j i = -t i j := by
    dsimp [t]
    rw [entry_skew]
    ring
  have hz : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun j _ => ht i j
  rw [Matrix.toBilin'_apply]
  exact (mul_eq_zero.mp (show 2 * (∑ i, ∑ j, t i j) = 0 by linear_combination hz)).resolve_left h2

theorem matrix_isAlt {ι : Type*} [Fintype ι] [LinearOrder ι] (J : UpperPairs ι → K)
    (h2 : (2:K) ≠ 0) : (matrix J).toBilin'.IsAlt := submatrix_isAlt J id h2

end Nonadditivity.ChartCore


