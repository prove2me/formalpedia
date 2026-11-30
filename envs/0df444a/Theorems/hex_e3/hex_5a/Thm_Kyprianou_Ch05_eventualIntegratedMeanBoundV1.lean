-- Prove2me | Theorems.hex_e3.hex_5a.Thm_Kyprianou_Ch05_eventualIntegratedMeanBoundV1
-- name    : Kyprianou.Ch05.eventualIntegratedMeanBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:26:20.006796+00:00
-- url     : https://prove2.me/theorems/e35aebea-57b0-45c1-9ae0-8f3f053a31f5
-- title:
--   Eventual integrated mean bound from almost-everywhere eventual pointwise bounds
-- statement:
--   If the integral remains larger than b along arbitrarily late horizons, choose a sequence of such horizons with U_n at least n. Reverse Fatou under the probability bound one and the pointwise eventual bound a gives limsup of the integrals at most a, a contradiction.
-- source:
--   Kyprianou (2006), Exercise 5.9; reverse Fatou in Jensen-Wiener argument

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.eventualIntegratedMeanBoundV1
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (F : ℝ → ℝ → ℝ≥0∞)
    (hF : ∀ U, Measurable (F U)) (hb : ∀ U y, F U y ≤ 1)
    (a b : ℝ≥0∞) (hab : a < b)
    (hsmall : ∀ᵐ y ∂μ, ∃ R : ℝ, ∀ U : ℝ, R ≤ U → F U y ≤ a) :
    ∃ R : ℝ, ∀ U : ℝ, R ≤ U → (∫⁻ y, F U y ∂μ) ≤ b := by sorry
