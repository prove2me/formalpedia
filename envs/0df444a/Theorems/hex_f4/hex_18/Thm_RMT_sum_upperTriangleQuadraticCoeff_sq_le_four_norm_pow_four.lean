-- Prove2me | Theorems.hex_f4.hex_18.Thm_RMT_sum_upperTriangleQuadraticCoeff_sq_le_four_norm_pow_four
-- name    : RMT.sum_upperTriangleQuadraticCoeff_sq_le_four_norm_pow_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:31:54.161872+00:00
-- url     : https://prove2.me/theorems/f4187c5b-a25c-516e-b831-838cdfbb295d
-- title:
--   RMT: sum upper Triangle Quadratic Coeff sq le four norm pow four
-- statement:
--   The RMT construction uses the sum upper Triangle Quadratic Coeff sq le four norm pow four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1961-L1994
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1961-L1994

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.sum_upperTriangleQuadraticCoeff_sq_le_four_norm_pow_four {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) ≤ 4 * ‖x‖ ^ 4 := by sorry
