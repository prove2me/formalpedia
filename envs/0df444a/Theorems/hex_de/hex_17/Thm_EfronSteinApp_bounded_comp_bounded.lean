-- Prove2me | Theorems.hex_de.hex_17.Thm_EfronSteinApp_bounded_comp_bounded
-- name    : EfronSteinApp.bounded_comp_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:02.471537+00:00
-- url     : https://prove2.me/theorems/de172d31-7ca2-546f-b203-5e2c6a947680
-- title:
--   Efron Stein App: bounded comp bounded
-- statement:
--   The composition of a bounded measurable function with any random variable is bounded.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L69-L71
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L69-L71

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}

theorem EfronSteinApp.bounded_comp_bounded {f : ℝ → ℝ} {X : Ω → ℝ} {C : ℝ}
    (hbdd : ∀ x : ℝ, ‖f x‖ ≤ C) :
    ∀ ω : Ω, ‖f (X ω)‖ ≤ C := by sorry
