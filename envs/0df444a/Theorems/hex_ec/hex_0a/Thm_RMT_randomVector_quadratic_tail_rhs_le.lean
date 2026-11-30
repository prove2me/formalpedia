-- Prove2me | Theorems.hex_ec.hex_0a.Thm_RMT_randomVector_quadratic_tail_rhs_le
-- name    : RMT.randomVector_quadratic_tail_rhs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:32:46.385689+00:00
-- url     : https://prove2.me/theorems/ec0aa398-8dc3-5672-a130-c4055cb3ccf6
-- title:
--   RMT: random Vector quadratic tail rhs le
-- statement:
--   The RMT construction uses the random Vector quadratic tail rhs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2777-L2864
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L2777-L2864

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

theorem RMT.randomVector_quadratic_tail_rhs_le {n : ℕ} (hn : 0 < n)
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t)
    (ht_le : t ≤ √(n : ℝ)) (hK_lower : 1 / (4 * exp 1 ^ 2) ≤ K ^ 2)
    {O F : ℝ} (hO_pos : 0 < O) (hO_le : O ≤ 1) (hF_sq : F ^ 2 = (n : ℝ)) :
    2 * exp (-(1 / (4 * hdpHansonWrightConstant)) *
        min ((√(n : ℝ) * t) ^ 2 / ((2 * K) ^ 4 * F ^ 2))
          ((√(n : ℝ) * t) / ((2 * K) ^ 2 * O))) ≤
      2 * exp (-(randomVectorLowerTailConstant * t ^ 2 / K ^ 4)) := by sorry
