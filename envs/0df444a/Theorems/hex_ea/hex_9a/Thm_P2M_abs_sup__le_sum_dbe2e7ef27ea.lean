-- Prove2me | Theorems.hex_ea.hex_9a.Thm_P2M_abs_sup__le_sum_dbe2e7ef27ea
-- name    : P2M_abs_sup__le_sum_dbe2e7ef27ea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:51.48805+00:00
-- url     : https://prove2.me/theorems/ea9ad6ba-081a-55df-8fe0-933d3009669d
-- title:
--   P2 M abs sup  le sum dbe2e7ef27ea: P2 M abs sup  le sum dbe2e7ef27ea
-- statement:
--   Bound `|sup' f| ≤ ∑ |fᵢ|` for finite sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L137-L143
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MeasureInfrastructure.lean#L137-L143

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem P2M_abs_sup__le_sum_dbe2e7ef27ea {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    |s.sup' hs f| ≤ ∑ i ∈ s, |f i| := by sorry

alias «abs_sup'_le_sum» := P2M_abs_sup__le_sum_dbe2e7ef27ea
