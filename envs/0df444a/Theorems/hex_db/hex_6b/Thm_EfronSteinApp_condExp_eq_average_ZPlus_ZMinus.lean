-- Prove2me | Theorems.hex_db.hex_6b.Thm_EfronSteinApp_condExp_eq_average_ZPlus_ZMinus
-- name    : EfronSteinApp.condExp_eq_average_ZPlus_ZMinus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:29.136314+00:00
-- url     : https://prove2.me/theorems/db6b41ec-a14b-53db-8cd8-ca3264d204fa
-- title:
--   Efron Stein App: cond Exp eq average ZPlus ZMinus
-- statement:
--   The conditional expectation E^{(i)}[Z] = (Z⁺ + Z⁻)/2
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L227-L229
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L227-L229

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

theorem EfronSteinApp.condExp_eq_average_ZPlus_ZMinus (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) :
    (ZPlus f ε i ω + ZMinus f ε i ω) / 2 =
    (1/2) * ZPlus f ε i ω + (1/2) * ZMinus f ε i ω := by sorry
