-- Prove2me | Theorems.hex_f8.hex_15.Thm_Noba2021_Bridges_positiveDiscountedOccupation
-- name    : Noba2021.Bridges.positiveDiscountedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:31:28.059139+00:00
-- url     : https://prove2.me/theorems/f8157621-9bef-5fbe-8015-729e7d5f87d4
-- title:
--   Strictly positive discounted occupation from an interior initial reserve
-- statement:
--   Right-continuity at zero gives each path a positive interval above a strictly lower threshold. A nonnegative discounted occupation with those intervals has strictly positive expectation.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.positiveDiscountedOccupation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℝ → Ω → ℝ)
    (a b q : ℝ) (hab : a < b)
    (hm : Measurable (fun z : Ω × ℝ => Y z.2 z.1))
    (hY : ∀ᵐ ω ∂P, Y 0 ω = b ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici (0:ℝ)) 0) :
    0 < ∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
      (Ici a).indicator (fun _ => ENNReal.ofReal (Real.exp (-q*t))) (Y t ω) ∂volume ∂P := by sorry
