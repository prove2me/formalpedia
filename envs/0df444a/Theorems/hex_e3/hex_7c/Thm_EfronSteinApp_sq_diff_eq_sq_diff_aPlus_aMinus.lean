-- Prove2me | Theorems.hex_e3.hex_7c.Thm_EfronSteinApp_sq_diff_eq_sq_diff_aPlus_aMinus
-- name    : EfronSteinApp.sq_diff_eq_sq_diff_aPlus_aMinus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:28.67992+00:00
-- url     : https://prove2.me/theorems/e37cf721-f15a-579f-997f-792cbf898b52
-- title:
--   Efron Stein App: sq diff eq sq diff a Plus a Minus
-- statement:
--   Key identity: (f(Sₙ) - f(Sₙ^{(i)}))² = (f(a⁺) - f(a⁻))²
--   This holds because:
--   - When εᵢ = 1: f(Sₙ) - f(Sₙ^{(i)}) = f(Sₙ) - f(Sₙ - 2/√n) = f(a⁺) - f(a⁻)
--   - When εᵢ = -1: f(Sₙ) - f(Sₙ^{(i)}) = -(f(a⁺) - f(a⁻)), but squaring gives the same result
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L199-L216
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L199-L216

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

theorem EfronSteinApp.sq_diff_eq_sq_diff_aPlus_aMinus (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ)
    (i : Fin n) (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - f (rademacherSumFlipped ε i ω))^2 =
    (f (aPlus ε i ω) - f (aMinus ε i ω))^2 := by sorry
