-- Prove2me | Theorems.hex_f8.hex_13.Thm_GaussianPoincare_memLp_of_compactlySupported
-- name    : GaussianPoincare.memLp_of_compactlySupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:29.579786+00:00
-- url     : https://prove2.me/theorems/f8131fd5-2810-5a40-9350-b953757c0a65
-- title:
--   Gaussian Poincare: mem Lp of compactly Supported
-- statement:
--   Helper: MemLp for bounded continuous functions
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L477-L486
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L477-L486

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

theorem GaussianPoincare.memLp_of_compactlySupported {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] : MemLp f 2 μ := by sorry
