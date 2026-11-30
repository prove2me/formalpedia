-- Prove2me | Theorems.hex_e7.hex_34.Thm_EfronSteinApp_sq_condExp_deviation_eq_quarter_sq_flip
-- name    : EfronSteinApp.sq_condExp_deviation_eq_quarter_sq_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:37.280342+00:00
-- url     : https://prove2.me/theorems/e734a82f-0b2e-5f8a-a0d4-3fc09d57c8ad
-- title:
--   Efron Stein App: sq cond Exp deviation eq quarter sq flip
-- statement:
--   **Key Lemma**: The squared conditional deviation equals 1/4 times the squared flipped difference.
--   (Z - E^{(i)}[Z])² = (1/4)(Z - Z^{(i)})²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L308-L313
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L308-L313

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
open RademacherApprox
variable {Ω : Type*} {n : ℕ}

theorem EfronSteinApp.sq_condExp_deviation_eq_quarter_sq_flip (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n)
    (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - (ZPlus f ε i ω + ZMinus f ε i ω) / 2)^2 =
    (1/4) * (f (rademacherSum ε n ω) - f (rademacherSumFlipped ε i ω))^2 := by sorry
