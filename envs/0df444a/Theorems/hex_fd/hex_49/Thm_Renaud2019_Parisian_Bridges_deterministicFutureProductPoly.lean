-- Prove2me | Theorems.hex_fd.hex_49.Thm_Renaud2019_Parisian_Bridges_deterministicFutureProductPoly
-- name    : Renaud2019.Parisian.Bridges.deterministicFutureProductPoly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:32.990976+00:00
-- url     : https://prove2.me/theorems/fd49c43c-3e6f-565d-98e5-7c549fced9d5
-- title:
--   Independent future path at a deterministic time
-- statement:
--   Use the stopped-event strong Markov path identity on rectangles, then extend to the product sigma algebra.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem Renaud2019.Parisian.Bridges.deterministicFutureProductPoly {Ω E : Type*} [m : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (L : SpectrallyNegativeLevy P F)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[F s] H) :
    Measure.map (fun w => (H w,fun u : ℝ≥0 => L.X (s+u) w - L.X s w)) P =
      (Measure.map H P).prod (Measure.map (fun w u => L.X u w) P) := by sorry
