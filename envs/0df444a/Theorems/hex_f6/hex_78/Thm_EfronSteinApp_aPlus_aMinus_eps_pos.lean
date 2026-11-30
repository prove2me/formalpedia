-- Prove2me | Theorems.hex_f6.hex_78.Thm_EfronSteinApp_aPlus_aMinus_eps_pos
-- name    : EfronSteinApp.aPlus_aMinus_eps_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:27.775916+00:00
-- url     : https://prove2.me/theorems/f678c2df-ca88-56a9-a7e0-94d418ed32f0
-- title:
--   Efron Stein App: a Plus a Minus eps pos
-- statement:
--   When εᵢ = 1: a⁺ = Sₙ and a⁻ = Sₙ - 2/√n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L175-L182
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L175-L182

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

theorem EfronSteinApp.aPlus_aMinus_eps_pos (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) (h : ε i ω = 1) :
    aPlus ε i ω = rademacherSum ε n ω ∧
    aMinus ε i ω = rademacherSum ε n ω - 2 / Real.sqrt n := by sorry
