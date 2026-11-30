-- Prove2me | Theorems.hex_e3.hex_6e.Thm_LCAntiConc_gaussian_envelope_from_mode
-- name    : LCAntiConc.gaussian_envelope_from_mode
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T11:27:09.208362+00:00
-- url     : https://prove2.me/theorems/e36e1fe4-1161-5850-835d-ab2591795e71
-- title:
--   Gaussian envelopes from the mode of a strongly log-concave density
-- statement:
--   Let $f$ be a nonnegative real function with an attained positive maximum at $t_0$. Let $\kappa\ge 0$, and suppose that $t\mapsto f(t)e^{\kappa t^2/2}$ is log-concave. Then
--   $$
--   f(t) \le f(t_0)e^{-\kappa(t-t_0)^2/2}
--   \quad\text{and}\quad
--   f(t) \le f(t_0)e^{\kappa t_0^2/2}e^{-\kappa t^2/4}
--   $$
--   for every $t$. These estimates isolate the scalar density comparison used in the integral-bound part of Lemma 4.13.
--
--   Stefan Tiegel, *Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions*, proof of Lemma 4.13, manuscript p. 30 (PDF p. 32), paragraph “Integral bound”. The statement makes the mode and quadratic-tilt assumptions explicit. Formalization by Alexander Richard Towell with substantial OpenAI Codex assistance.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, STOC 2027 submission #1470, proof of Lemma 4.13, manuscript p. 30 (PDF p. 32), paragraph Integral bound; https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1470.pdf#page=32.

import Mathlib

namespace LCAntiConc

theorem gaussian_envelope_from_mode (f : ℝ → ℝ) (κ t₀ : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hκ : 0 ≤ κ) (hpos : 0 < f t₀) (hmode : ∀ t, f t ≤ f t₀)
    (hconc : ∀ x y, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      Real.rpow (f x * Real.exp (κ * x^2 / 2)) (1 - θ) *
        Real.rpow (f y * Real.exp (κ * y^2 / 2)) θ ≤
      f ((1 - θ) * x + θ * y) * Real.exp (κ * ((1 - θ) * x + θ * y)^2 / 2)) :
    ∀ t, (f t ≤ f t₀ * Real.exp (-(κ * (t - t₀)^2 / 2))) ∧
      (f t ≤ (f t₀ * Real.exp (κ * t₀^2 / 2)) * Real.exp (-(κ * t^2 / 4))) := by sorry

end LCAntiConc
