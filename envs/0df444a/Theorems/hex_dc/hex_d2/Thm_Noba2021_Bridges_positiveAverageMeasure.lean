-- Prove2me | Theorems.hex_dc.hex_d2.Thm_Noba2021_Bridges_positiveAverageMeasure
-- name    : Noba2021.Bridges.positiveAverageMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:23:58.551629+00:00
-- url     : https://prove2.me/theorems/dcd29efa-164a-53cf-80d8-43d7d131dcb5
-- title:
--   Shift averaging represented by a probability measure
-- statement:
--   The normalized Lebesgue measure on the positive shift interval gives the same real average and is supported on that interval.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveAverageMeasure (ε : ℝ) (hε : 0 < ε) :
    let S := Ioc ε (2*ε)
    let μ := ENNReal.ofReal (ε⁻¹) • (volume.restrict S : Measure ℝ)
    IsProbabilityMeasure μ ∧ (∀ᵐ s ∂μ, s∈S) ∧
    (∀ g : ℝ → ℝ, IntervalIntegrable g volume ε (2*ε) → Integrable g μ) ∧
    ∀ g : ℝ → ℝ, (∫ s, g s ∂μ)=(∫ s in ε..2*ε, g s)/ε := by sorry
