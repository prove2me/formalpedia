-- Prove2me | Theorems.hex_e4.hex_33.Thm_Noba2021_Bridges_uniformDynkinStepError
-- name    : Noba2021.Bridges.uniformDynkinStepError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:03:44.264223+00:00
-- url     : https://prove2.me/theorems/e43335b9-c0e7-5f15-b245-772f0cc8d6dc
-- title:
--   Uniform generator expectation bounds yield a uniform first-order step error
-- statement:
--   Use the Dynkin time integral and compare the integrand to a statewise constant bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.uniformDynkinStepError (T w G : ℝ → ℝ) (A : ℝ → ℝ → ℝ)
    (q h K M : ℝ) (hh : 0 ≤ h) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hDynkin : ∀ x ≥ 0, T x-w x = ∫ s in (0:ℝ)..h, A x s)
    (hA : ∀ x ≥ 0, IntervalIntegrable (A x) volume 0 h)
    (herr : ∀ x ≥ 0, ∀ s ∈ Icc 0 h, A x s-G x ≤ K*M)
    (hHJB : ∀ x ≥ 0, G x ≤ q*w x) :
    ∀ x ≥ 0, T x-w x ≤ h*(q*w x+K*M) := by sorry
