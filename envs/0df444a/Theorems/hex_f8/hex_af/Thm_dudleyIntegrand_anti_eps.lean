-- Prove2me | Theorems.hex_f8.hex_af.Thm_dudleyIntegrand_anti_eps
-- name    : dudleyIntegrand_anti_eps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:32.175627+00:00
-- url     : https://prove2.me/theorems/f8afe50e-b1dc-5227-979f-145dd174b63e
-- title:
--   dudley Integrand anti eps: dudley Integrand anti eps
-- statement:
--   Dudley integrand is monotone in epsilon (anti-monotone: larger eps → smaller value).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L418-L421
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L418-L421

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dudleyIntegrand_anti_eps {eps1 eps2 : ℝ} {s : Set A}
    (heps : eps1 ≤ eps2) (hfin1 : coveringNumber eps1 s < ⊤) :
    dudleyIntegrand eps2 s ≤ dudleyIntegrand eps1 s := by sorry
