-- Prove2me | Theorems.hex_fd.hex_cb.Thm_Noba2018_Periodic_Bridges_bochnerNonnegativeMomentOfLIntegral
-- name    : Noba2018.Periodic.Bridges.bochnerNonnegativeMomentOfLIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:33:08.900318+00:00
-- url     : https://prove2.me/theorems/fdcb959b-d2d1-568f-96b0-5e7bcf178896
-- title:
--   Bochner Nonnegative Moment Of LIntegral
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.bochnerNonnegativeMomentOfLIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℝ) (hMea : Measurable F) (hNon : ∀ᵐ w ∂μ, 0 ≤ F w)
    (m : ℝ) (hm : 0 ≤ m)
    (hLin : (∫⁻ w, ENNReal.ofReal (F w) ∂μ) = ENNReal.ofReal m) :
    Integrable F μ ∧ ∫ w, F w ∂μ = m := by sorry
