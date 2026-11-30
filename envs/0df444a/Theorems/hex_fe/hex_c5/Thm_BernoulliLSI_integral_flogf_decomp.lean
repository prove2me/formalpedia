-- Prove2me | Theorems.hex_fe.hex_c5.Thm_BernoulliLSI_integral_flogf_decomp
-- name    : BernoulliLSI.integral_flogf_decomp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:20.558135+00:00
-- url     : https://prove2.me/theorems/fec50e79-a6f9-562a-9259-cddc15541097
-- title:
--   Bernoulli LSI: integral flogf decomp
-- statement:
--   f log f integral decomposition over the last coordinate
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L585-L589
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L585-L589

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}

theorem BernoulliLSI.integral_flogf_decomp {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∫ ε, f ε * log (f ε) ∂(bernoulliUniform (n+1)) =
    ∫ ε', (f (Fin.snoc ε' true) * log (f (Fin.snoc ε' true)) +
           f (Fin.snoc ε' false) * log (f (Fin.snoc ε' false))) / 2 ∂(bernoulliUniform n) := by sorry
