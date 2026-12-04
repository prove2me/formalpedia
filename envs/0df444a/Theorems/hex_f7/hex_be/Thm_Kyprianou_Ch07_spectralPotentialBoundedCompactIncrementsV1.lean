-- Prove2me | Theorems.hex_f7.hex_be.Thm_Kyprianou_Ch07_spectralPotentialBoundedCompactIncrementsV1
-- name    : Kyprianou.Ch07.spectralPotentialBoundedCompactIncrementsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:36:27.607151+00:00
-- url     : https://prove2.me/theorems/f7be2e8e-497a-59ed-b20b-e2d6d987a280
-- title:
--   Compact displacement bounds the Fourier resolvent increments
-- statement:
--   With a quadratic characteristic gap at zero, a strict modulus gap off the zero window, and an integrable real boundary spectrum, the Fourier resolvent potential has uniformly bounded increments over each bounded displacement, independently of the base point and discount.
-- source:
--   Kyprianou (2006), Theorem 7.4; Port–Stone compact-test potential proof.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.spectralPotentialBoundedCompactIncrementsV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g)
    (hIg : Integrable g) (hg0 : ∀ θ, 0 ≤ g θ)
    (ρ c q : ℝ) (hρ : 0 < ρ) (hc : 0 < c) (hq0 : 0 ≤ q) (hq : q < 1)
    (hNear : ∀ θ, |θ| < ρ → c*θ^2 ≤ 1-(charFun M θ).re)
    (hFar : ∀ θ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (hBR : Integrable (fun θ => g θ*((1-charFun M θ)⁻¹).re))
    (G : ℝ → ℝ → ℝ)
    (hG : ∀ r : ℝ, 1/2 ≤ r → r < 1 → ∀ x : ℝ, G r x =
      (∫ θ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ)*(1-(r:ℂ)*charFun M θ)⁻¹).re)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 1/2 ≤ r → r < 1 → ∀ x h : ℝ, |h| ≤ K →
      |G r (x+h)-G r x| ≤ B := by
  sorry
