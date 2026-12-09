-- Prove2me | Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
-- name    : Noba2021.Bridges.realLevyLawAdapter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:29:41.59308+00:00
-- url     : https://prove2.me/theorems/f07363ea-2475-5d37-833a-4514ecbfcc10
-- title:
--   Actual Lévy process law adapter
-- statement:
--   The model gives the exact measurable real Lévy law with independent stationary increments used in the chapter 7 oscillation bound.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.realLevyLawAdapter {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    Kyprianou.Ch06.IsRealLevyProcess P M.X := by sorry
