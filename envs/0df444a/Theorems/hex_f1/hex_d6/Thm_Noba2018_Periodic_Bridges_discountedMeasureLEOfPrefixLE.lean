-- Prove2me | Theorems.hex_f1.hex_d6.Thm_Noba2018_Periodic_Bridges_discountedMeasureLEOfPrefixLE
-- name    : Noba2018.Periodic.Bridges.discountedMeasureLEOfPrefixLE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:02.791485+00:00
-- url     : https://prove2.me/theorems/f1d6dec9-8d63-5d1d-9907-5535b5105bac
-- title:
--   Earlier cumulative payment dominance bounds discounted value
-- statement:
--   If one real-line payment measure has no more mass before every threshold than another, it has no greater integral against a positive exponential discount.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedMeasureLEOfPrefixLE (μ ν : Measure ℝ) (q : ℝ) (hq : 0 < q)
    (h : ∀ t : ℝ, μ (Iio t) ≤ ν (Iio t)) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(q*t))) ∂μ) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(q*t))) ∂ν := by sorry
