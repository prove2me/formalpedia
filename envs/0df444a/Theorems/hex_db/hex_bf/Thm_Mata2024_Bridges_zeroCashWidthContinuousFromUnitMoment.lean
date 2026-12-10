-- Prove2me | Theorems.hex_db.hex_bf.Thm_Mata2024_Bridges_zeroCashWidthContinuousFromUnitMoment
-- name    : Mata2024.Bridges.zeroCashWidthContinuousFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:14:10.210095+00:00
-- url     : https://prove2.me/theorems/dbbfd306-cc85-5602-816f-e21c7098dbf7
-- title:
--   zeroCashWidthContinuousFromUnitMoment
-- statement:
--   Convergence of discounted regulators from positive to zero barrier width in the bounded-variation case.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.zeroCashWidthContinuousFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x : ℝ) (hBV : BV M) :
    Tendsto (VL M q x) (𝓝[>]0) (𝓝 (VL M q x 0)) ∧
      Tendsto (VR M q x) (𝓝[>]0) (𝓝 (VR M q x 0)) := by sorry
