-- Prove2me | Theorems.hex_f7.hex_2c.Thm_Mata2024_Bridges_levyIncrementGridMeanFromUnitMoment
-- name    : Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T14:49:10.022548+00:00
-- url     : https://prove2.me/theorems/f72cd8b2-9f9c-5258-88e6-93bc35c9cc41
-- title:
--   levyIncrementGridMeanFromUnitMoment
-- statement:
--   The increments have stationary laws, and grid means are additive when the unit increment is integrable.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unusedVariables false

theorem Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    (∀ s d : ℝ≥0, P.map (fun ω => M.X (s+d) ω-M.X s ω) = P.map (M.X d)) ∧
    ∀ d : ℝ≥0, ∀ n : ℕ, (∫ ω, M.X ((n:ℝ≥0)*d) ω ∂P) =
      (n:ℝ)*(∫ ω, M.X d ω ∂P) := by sorry
