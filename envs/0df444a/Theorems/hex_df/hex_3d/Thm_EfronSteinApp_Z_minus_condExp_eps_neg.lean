-- Prove2me | Theorems.hex_df.hex_3d.Thm_EfronSteinApp_Z_minus_condExp_eps_neg
-- name    : EfronSteinApp.Z_minus_condExp_eps_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:00.663269+00:00
-- url     : https://prove2.me/theorems/df3df830-b600-55ed-862e-6ddd4cd81cd3
-- title:
--   Efron Stein App: Z minus cond Exp eps neg
-- statement:
--   When εᵢ = -1, Z = Z⁻
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L241-L247
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L241-L247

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

theorem EfronSteinApp.Z_minus_condExp_eps_neg (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω)
    (h : ε i ω = -1) :
    f (rademacherSum ε n ω) = ZMinus f ε i ω := by sorry
