-- Prove2me | Theorems.hex_e1.hex_c9.Thm_RMT_singular_value_sandwich_of_sampleCovarianceDeviationOperatorNorm_le_max
-- name    : RMT.singular_value_sandwich_of_sampleCovarianceDeviationOperatorNorm_le_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:30:19.263523+00:00
-- url     : https://prove2.me/theorems/e1c98622-8aa5-5d3f-8d8c-63b9190a1d4d
-- title:
--   RMT: singular value sandwich of sample Covariance Deviation Operator Norm le max
-- statement:
--   The RMT construction uses the singular value sandwich of sample Covariance Deviation Operator Norm le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L411-L427
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L411-L427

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

theorem RMT.singular_value_sandwich_of_sampleCovarianceDeviationOperatorNorm_le_max
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hdev : sampleCovarianceDeviationOperatorNorm A ≤
      max (B / √(m : ℝ)) ((B / √(m : ℝ)) ^ 2)) :
    √(m : ℝ) - B ≤ matrixSmallestSingularValue A ∧
      matrixSmallestSingularValue A ≤ matrixLargestSingularValue A ∧
        matrixLargestSingularValue A ≤ √(m : ℝ) + B := by sorry
