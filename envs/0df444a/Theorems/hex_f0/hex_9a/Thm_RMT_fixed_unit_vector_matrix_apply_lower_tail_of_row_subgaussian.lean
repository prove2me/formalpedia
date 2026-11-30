-- Prove2me | Theorems.hex_f0.hex_9a.Thm_RMT_fixed_unit_vector_matrix_apply_lower_tail_of_row_subgaussian
-- name    : RMT.fixed_unit_vector_matrix_apply_lower_tail_of_row_subgaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:23.995919+00:00
-- url     : https://prove2.me/theorems/f09af347-708c-54d4-a9ab-3367ad8a41b2
-- title:
--   RMT: fixed unit vector matrix apply lower tail of row subgaussian
-- statement:
--   The RMT construction uses the fixed unit vector matrix apply lower tail of row subgaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2976-L3000
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2976-L3000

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

theorem RMT.fixed_unit_vector_matrix_apply_lower_tail_of_row_subgaussian {m n : ℕ}
    (hm : 0 < m) {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ∀ t : ℝ, 0 < t →
      (μ {ω | √(m : ℝ) - t ≤ ‖(randomMatrix A ω).toEuclideanLin x‖}).toReal ≥
        1 - 2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by sorry
