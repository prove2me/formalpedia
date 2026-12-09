-- Prove2me | Theorems.hex_f7.hex_7b.Thm_Noba2021_Bridges_discountedUniformGeneratorError
-- name    : Noba2021.Bridges.discountedUniformGeneratorError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:30.57691+00:00
-- url     : https://prove2.me/theorems/f77b0bbf-fc24-53ff-ae69-0c0117da660d
-- title:
--   Discounted one-step generator error on a compact reserve band
-- statement:
--   Convert the uniform free Lévy-step approximation to the exact discounted generator approximation, uniformly on bounded states.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedUniformGeneratorError (q : ℝ) (hq : 0≤q)
    (K : Set ℝ) (w g : ℝ → ℝ) (W G : ℝ) (hW : 0≤W) (hG : 0≤G)
    (hWB : ∀ y∈K, |w y|≤W) (hGB : ∀ y∈K, |g y|≤G)
    (V : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0)) (hapos : ∀ t, 0≤a t)
    (hStep : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈K, |V t y-w y-t*g y|≤t*a t) :
    ∃ B : ℝ → ℝ, (∀ t, 0≤B t) ∧ Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0) ∧
       ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈K,
       |Real.exp (-q*t)*V t y-w y-t*(g y-q*w y)|≤t*B t := by sorry
