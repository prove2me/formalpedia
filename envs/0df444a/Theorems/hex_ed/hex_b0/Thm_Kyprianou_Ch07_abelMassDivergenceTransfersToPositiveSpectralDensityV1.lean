-- Prove2me | Theorems.hex_ed.hex_b0.Thm_Kyprianou_Ch07_abelMassDivergenceTransfersToPositiveSpectralDensityV1
-- name    : Kyprianou.Ch07.abelMassDivergenceTransfersToPositiveSpectralDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:00:47.291741+00:00
-- url     : https://prove2.me/theorems/edb0fd15-52a9-5939-af4e-2745940d18cf
-- title:
--   Divergent local Abel mass forces divergence against a positive spectral density
-- statement:
--   A continuous nonnegative integrable spectral density with a strictly positive value at zero has divergent Abel integral if a tent-weighted local Abel integral diverges and there is a strict modulus gap away from zero.
-- source:
--   Kyprianou (2006), Theorem 7.4; compact-test spectral estimates.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.abelMassDivergenceTransfersToPositiveSpectralDensityV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (g : ℝ → ℝ) (hg : Continuous g)
    (hgI : Integrable g) (hg0 : ∀ θ, 0 ≤ g θ) (hgP : 0 < g 0)
    (hGap : ∀ ρ : ℝ, 0 < ρ → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ θ : ℝ, ρ ≤ |θ| → ‖charFun M θ‖ ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < 1)
    (hDiv : Tendsto (fun n => ∫ θ in Icc (-δ) δ,
      (δ-|θ|)*((1-(r n:ℂ)*charFun M θ)⁻¹).re) atTop atTop) :
    Tendsto (fun n => ∫ θ, g θ*((1-(r n:ℂ)*charFun M θ)⁻¹).re) atTop atTop := by
  sorry
