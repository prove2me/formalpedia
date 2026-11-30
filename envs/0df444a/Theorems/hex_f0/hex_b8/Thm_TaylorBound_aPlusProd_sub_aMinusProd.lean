-- Prove2me | Theorems.hex_f0.hex_b8.Thm_TaylorBound_aPlusProd_sub_aMinusProd
-- name    : TaylorBound.aPlusProd_sub_aMinusProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:05.749348+00:00
-- url     : https://prove2.me/theorems/f0b8006f-2c99-5224-83a5-90bc4f5a86de
-- title:
--   Taylor Bound: a Plus Prod sub a Minus Prod
-- statement:
--   The difference `a⁺ - a⁻ = 2/√n` is constant (independent of x).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L42-L45
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L42-L45

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]

theorem TaylorBound.aPlusProd_sub_aMinusProd (x : RademacherSpace n) :
    aPlusProd n 0 x - aMinusProd n 0 x = 2 / Real.sqrt n := by sorry
