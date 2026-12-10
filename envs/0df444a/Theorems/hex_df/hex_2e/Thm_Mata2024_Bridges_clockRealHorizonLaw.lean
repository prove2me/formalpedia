-- Prove2me | Theorems.hex_df.hex_2e.Thm_Mata2024_Bridges_clockRealHorizonLaw
-- name    : Mata2024.Bridges.clockRealHorizonLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:05:31.754636+00:00
-- url     : https://prove2.me/theorems/df2eae86-1a09-523e-84c7-85cb46d6a652
-- title:
--   Exact real-valued law from exponential horizon survival
-- statement:
--   Exact real-valued law from exponential horizon survival. The statement preserves the exact path and measurability assumptions of the clock reduction.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.clockRealHorizonLaw {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℝ≥0) (hT : Measurable T) (r : ℝ) (hr : 0 < r)
    (ht : ∀ t : ℝ≥0, P {ω | t < T ω} = ENNReal.ofReal (Real.exp (-r*(t:ℝ)))) :
    P.map (fun ω => (T ω:ℝ)) = expMeasure r := by sorry
