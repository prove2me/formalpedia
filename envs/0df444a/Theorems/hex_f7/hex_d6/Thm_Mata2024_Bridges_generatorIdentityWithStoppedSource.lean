-- Prove2me | Theorems.hex_f7.hex_d6.Thm_Mata2024_Bridges_generatorIdentityWithStoppedSource
-- name    : Mata2024.Bridges.generatorIdentityWithStoppedSource
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:52:49.03247+00:00
-- url     : https://prove2.me/theorems/f7d61dc1-beae-5569-b2a4-91e7b1fe4f65
-- title:
--   GeneratorIdentityWithStoppedSource
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.generatorIdentityWithStoppedSource (T : ℝ → ℝ) (w Γ q : ℝ)
    (a b H : ℝ → ℝ) (c : ℝ)
    (hH : Tendsto (fun t => H t/t) (𝓝[>] (0:ℝ)) (𝓝 c))
    (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) (hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 0))
    (hApprox : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |T t-w-t*Γ| ≤ t*a t)
    (hHarmonic : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), |Real.exp (-q*t)*T t-w+H t| ≤ t*b t) :
    Γ-q*w+c=0 := by sorry
