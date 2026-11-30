-- Prove2me | Theorems.hex_ef.hex_a3.Thm_FiniteEnergyPlane_norm_fourierCoeffOn_mul_pow_le
-- name    : FiniteEnergyPlane.norm_fourierCoeffOn_mul_pow_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T14:54:28.403551+00:00
-- url     : https://prove2.me/theorems/efa39b4b-99b1-54c3-b43a-6be971089112
-- title:
--   Rapid decay of the Fourier coefficients of a smooth periodic function
-- statement:
--   Let $\gamma:\mathbb{R}\to\mathbb{C}$ be smooth and $1$-periodic, with Fourier coefficients
--   $$\hat\gamma(n)=\int_0^1 \gamma(t)\,e^{-2\pi i n t}\,dt,\qquad n\in\mathbb{Z}.$$
--   Then for every $m\in\mathbb{N}$ there is a constant $C_m$ with
--   $$|\hat\gamma(n)|\,|n|^m\le C_m\qquad\text{for all } n\in\mathbb{Z}.$$
--
--   Role: the Fourier coefficients of smooth periodic data decay faster than every power, which is what is needed to sum Fourier series with all their derivatives.
--
--   **Formalization Note** The coefficients are Mathlib's `fourierCoeffOn zero_lt_one γ n` on the interval $[0,1]$; smoothness is `ContDiff ℝ ∞ γ` and periodicity is `Function.Periodic γ 1`.
-- source:
--   Standard (Fourier series of smooth periodic functions); used for the disk Riemann–Hilbert problem in U. Hryniewicz, J. Symplectic Geom. 12 (2014), § 3

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace FiniteEnergyPlane

open scoped ContDiff

/-- The Fourier coefficients on `[0, 1]` of a smooth `1`-periodic function `γ : ℝ → ℂ` decay
faster than every power of `n`. -/
theorem norm_fourierCoeffOn_mul_pow_le (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℤ, ‖fourierCoeffOn zero_lt_one γ n‖ * |(n : ℝ)| ^ m ≤ C := by
  sorry

end FiniteEnergyPlane
