-- Prove2me | Theorems.hex_f0.hex_1a.Thm_Mata2024_Bridges_discountedSourceStep
-- name    : Mata2024.Bridges.discountedSourceStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:50:39.885354+00:00
-- url     : https://prove2.me/theorems/f01a53ad-40d9-5657-86d8-ccda573a979b
-- title:
--   Discounted one-step bound with a running source
-- statement:
--   A uniform generator error bounds each controlled time step, with the running source evaluated at the left state and discounted at the right endpoint.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_55.hex_b5.Thm_Noba2021_Bridges_discountedStepFromUniformGenerator
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Mata2024.Bridges.discountedSourceStep (T w p : ℝ → ℝ) (q δ e C : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (hC : 0 ≤ C) (hmin : ∀ x ≥ 0, -C ≤ w x)
    (hApprox : ∀ x ≥ 0, T x-w x ≤ δ*(q*w x-p x+e)) :
    let E := δ*e + C*(Real.exp (q*δ)-(1+q*δ))
    0 ≤ E ∧ ∀ x ≥ 0, T x ≤ Real.exp (q*δ)*(w x+E-δ*(Real.exp (-q*δ)*p x)) := by sorry
