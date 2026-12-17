-- Prove2me | Theorems.hex_e5.hex_76.Thm_Young_Hybrid_gauss_shift
-- name    : Young.Hybrid.gauss_shift
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:10.317565+00:00
-- url     : https://prove2.me/theorems/e5767271-3183-5104-92f9-17040651af7a
-- title:
--   Contour shift past a simple pole against the Gaussian weight
-- statement:
--   **Contour shift past a simple pole against the Gaussian weight.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussShift`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussShift.lean#L88-L200

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.gauss_shift {X σ₀ σ₁ s₀ : ℝ} (hX : 0 < X) (h0 : σ₀ < s₀) (h1 : s₀ < σ₁)
    {U : Set ℂ} (hU : IsOpen U) (hsub : {s : ℂ | σ₀ ≤ s.re ∧ s.re ≤ σ₁} ⊆ U)
    {Z E F : ℂ → ℂ} (hZ : ∀ s ∈ U, s ≠ s₀ → Z s = (s - s₀)⁻¹ * E s + F s)
    (hE : DifferentiableOn ℂ E U) (hF : DifferentiableOn ℂ F U)
    {K : ℝ} {A : ℕ}
    (hbound : ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → 1 ≤ |s.im| → ‖Z s‖ ≤ K * (1 + |s.im|) ^ A) :
    (∫ y : ℝ, gwM (σ₁ + y * I) * (X : ℂ) ^ (σ₁ + y * I) * Z (σ₁ + y * I)) =
      2 * Real.pi * (gwM s₀ * (X : ℂ) ^ (s₀ : ℂ) * E s₀) +
        ∫ y : ℝ, gwM (σ₀ + y * I) * (X : ℂ) ^ (σ₀ + y * I) * Z (σ₀ + y * I) := by sorry
