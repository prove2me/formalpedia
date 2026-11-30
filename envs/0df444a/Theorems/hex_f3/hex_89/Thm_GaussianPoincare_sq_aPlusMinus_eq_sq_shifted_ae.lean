-- Prove2me | Theorems.hex_f3.hex_89.Thm_GaussianPoincare_sq_aPlusMinus_eq_sq_shifted_ae
-- name    : GaussianPoincare.sq_aPlusMinus_eq_sq_shifted_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:50.128956+00:00
-- url     : https://prove2.me/theorems/f389f2f5-c435-5c05-a54a-9a7b85ae90d2
-- title:
--   Gaussian Poincare: sq a Plus Minus eq sq shifted ae
-- statement:
--   Almost everywhere version of the squared difference identity.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1005-L1010
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1005-L1010

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.sq_aPlusMinus_eq_sq_shifted_ae (n : ℕ) [NeZero n] {f : ℝ → ℝ} :
    ∀ᵐ x ∂(rademacherProductMeasure n),
    (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 =
    (f (rademacherSumProd n x) - f (rademacherSumShifted n 0 x))^2 := by sorry
