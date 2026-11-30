-- Prove2me | Theorems.hex_f0.hex_2d.Thm_GaussianPoincare_tendsto_sqrt_atTop
-- name    : GaussianPoincare.tendsto_sqrt_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:47.274446+00:00
-- url     : https://prove2.me/theorems/f02d7176-2b21-5873-b09d-b7c098800c7e
-- title:
--   Gaussian Poincare: tendsto sqrt at Top
-- statement:
--   `√·` tends to `atTop`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L43-L45
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L43-L45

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

theorem GaussianPoincare.tendsto_sqrt_atTop : Tendsto (√·) atTop atTop := by sorry
