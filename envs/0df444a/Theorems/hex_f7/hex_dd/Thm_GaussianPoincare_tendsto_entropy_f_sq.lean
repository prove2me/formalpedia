-- Prove2me | Theorems.hex_f7.hex_dd.Thm_GaussianPoincare_tendsto_entropy_f_sq
-- name    : GaussianPoincare.tendsto_entropy_f_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:49.709603+00:00
-- url     : https://prove2.me/theorems/f7dd1921-7d04-56fe-b1fd-60a00bc8b943
-- title:
--   Gaussian Poincare: tendsto entropy f sq
-- statement:
--   **Entropy Convergence Theorem**
--
--   For f ∈ C_c²(ℝ), as n → ∞:
--     Ent[f(Sₙ)² ; μₙ] → Ent[f(X)² ; N(0,1)]
--
--   where Sₙ = (1/√n) ∑ᵢ εᵢ is the normalized Rademacher sum and X ~ N(0,1).
--
--   This follows from weak convergence (CLT): since f² * log(f²) is bounded continuous
--   for compactly supported smooth f, the expectations converge.
--
--   The entropy is defined as:
--     Ent_μ(g) = ∫ g log g dμ - (∫ g dμ) log(∫ g dμ)
--
--   For g = (f ∘ Sₙ)², both terms converge:
--   - ∫ (f(x))² log((f(x))²) d(law of Sₙ) → ∫ (f(x))² log((f(x))²) d(Gaussian)
--   - ∫ (f(x))² d(law of Sₙ) → ∫ (f(x))² d(Gaussian)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1213-L1234
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L1213-L1234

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

theorem GaussianPoincare.tendsto_entropy_f_sq {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Tendsto (fun n => LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2))
      atTop (𝓝 (LogSobolev.entropy stdGaussianMeasure (fun x => (f x)^2))) := by sorry
