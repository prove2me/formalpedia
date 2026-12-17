-- Prove2me | Theorems.hex_e7.hex_c9.Thm_Young_Hybrid_contour_shift
-- name    : Young.Hybrid.contour_shift
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:24.31927+00:00
-- url     : https://prove2.me/theorems/e7c9f3a3-33a9-5eec-94dd-f367135b4a9f
-- title:
--   Contour shift past a simple pole
-- statement:
--   **Contour shift past a simple pole**: $\int  f(b + it) dt - \int  f(a + it) dt = 2\pi  c$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ContourShift`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ContourShift.lean#L204-L292

import Mathlib

open MeasureTheory Set Complex Filter Topology intervalIntegral

theorem Young.Hybrid.contour_shift {f G : ℂ → ℂ} {a b : ℝ} {s₀ c : ℂ} (ha : a < s₀.re) (hb : s₀.re < b)
    (hG : DifferentiableOn ℂ G (Icc a b ×ℂ univ))
    (hfG : ∀ s, s ≠ s₀ → f s = G s + c / (s - s₀))
    (hfa : Integrable fun t : ℝ ↦ f (a + t * I)) (hfb : Integrable fun t : ℝ ↦ f (b + t * I))
    (hdec : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc a b,
      ‖f (σ + T * I)‖ ≤ ε ∧ ‖f (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ ε) :
    (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I) = 2 * Real.pi * c := by sorry
