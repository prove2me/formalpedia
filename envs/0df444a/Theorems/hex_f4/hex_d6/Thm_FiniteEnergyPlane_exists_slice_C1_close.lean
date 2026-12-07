-- Prove2me | Theorems.hex_f4.hex_d6.Thm_FiniteEnergyPlane_exists_slice_C1_close
-- name    : FiniteEnergyPlane.exists_slice_C1_close
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:38:17.839331+00:00
-- url     : https://prove2.me/theorems/f4d6eec3-91d0-5860-aa2e-4b32cd140f75
-- title:
--   Slices of a C¹ map on (-ε, ε) × D̄ depend continuously on the parameter in C¹
-- statement:
--   Let $E$ be a real normed space, $\bar D\subset\mathbb{C}$ the closed unit disk, and $\Phi:\mathbb{R}\times\mathbb{C}\to E$ a map that is $C^1$ on $(-\varepsilon,\varepsilon)\times\bar D$. Let $\tau_0\in(-\varepsilon,\varepsilon)$ and $\eta>0$. Then there is $\sigma>0$ such that for every $\tau\in(-\varepsilon,\varepsilon)$ with $|\tau-\tau_0|<\sigma$ and every $z\in\bar D$,
--   $$|\Phi(\tau,z)-\Phi(\tau_0,z)|\le\eta\quad\text{and}\quad\big\|D\Phi_\tau(z)-D\Phi_{\tau_0}(z)\big\|\le\eta,$$
--   where $\Phi_\tau=\Phi(\tau,\cdot)$ and $D\Phi_\tau(z)$ is its derivative within $\bar D$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family`; the members of a $C^1$ family of disks vary continuously in $C^1(\bar D)$.
--
--   **Formalization Note** $C^1$ is `ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1)`; $D\Phi_\tau(z)$ is `fderivWithin ℝ (fun w => Φ (τ, w)) (closedBall 0 1) z`.
-- source:
--   Elementary real analysis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric

/-- Let `Φ : ℝ × ℂ → E` be `C¹` on `(-ε, ε) × D̄`. Then the slices `Φ(τ, ·)` depend continuously on `τ` in the
`C¹` distance on the closed disk: for `τ₀ ∈ (-ε, ε)` and `η > 0`, every slice with `τ` close enough to `τ₀` is
within `η` of `Φ(τ₀, ·)`, together with its derivative within `D̄`, at every point of `D̄`. -/
theorem exists_slice_C1_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (Φ : ℝ × ℂ → E) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1))
    (τ₀ : ℝ) (hτ₀ : τ₀ ∈ Set.Ioo (-ε) ε) (η : ℝ) (hη : 0 < η) :
    ∃ σ > 0, ∀ τ ∈ Set.Ioo (-ε) ε, |τ - τ₀| < σ → ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖Φ (τ, z) - Φ (τ₀, z)‖ ≤ η ∧
      ‖fderivWithin ℝ (fun w => Φ (τ, w)) (closedBall 0 1) z -
        fderivWithin ℝ (fun w => Φ (τ₀, w)) (closedBall 0 1) z‖ ≤ η := by
  sorry

end FiniteEnergyPlane
