-- Prove2me | Theorems.hex_f6.hex_d5.Thm_RMT_one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one
-- name    : RMT.one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:57.422514+00:00
-- url     : https://prove2.me/theorems/f6d54cec-f0c8-5c77-b0de-8b0121d0bdac
-- title:
--   RMT: one div four exp sq le sq of subgaussian second moment one
-- statement:
--   The RMT construction uses the one div four exp sq le sq of subgaussian second moment one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2696-L2717
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2696-L2717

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

theorem RMT.one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hX_subG : HasSubgaussianMGF X ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ)
    (hsecond : ∫ ω, X ω ^ 2 ∂μ = 1) :
    1 / (4 * exp 1 ^ 2) ≤ K ^ 2 := by sorry
