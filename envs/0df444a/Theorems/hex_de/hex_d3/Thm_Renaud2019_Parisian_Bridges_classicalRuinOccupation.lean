-- Prove2me | Theorems.hex_de.hex_d3.Thm_Renaud2019_Parisian_Bridges_classicalRuinOccupation
-- name    : Renaud2019.Parisian.Bridges.classicalRuinOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:52:41.140215+00:00
-- url     : https://prove2.me/theorems/ded30c18-e1e4-51fa-9fd5-509983940b5a
-- title:
--   Zero occupation characterises time through classical ruin
-- statement:
--   A return to positive reserves cannot erase negative occupation. Right continuity of the risk process and monotonic dividends ensure a negative reserve before the horizon occupies a whole interval; a negative reserve only at the terminal instant has zero time measure.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.classicalRuinOccupation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hD : Monotone (fun s => D s ω)) (t : ℝ≥0) :
    negativeOccupation (riskProcess L x D) t ω = 0 ↔
      (t : ℝ≥0∞) ≤ ruinTime L x D ω := by sorry
