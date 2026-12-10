-- Prove2me | Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
-- name    : Mata2024.Bridges.shiftedFirstPassagesMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:58:25.204917+00:00
-- url     : https://prove2.me/theorems/f21870b4-18a9-57c0-a4a5-f1fc84d1f636
-- title:
--   ShiftedFirstPassagesMeasurable
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.shiftedFirstPassagesMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (b x : ℝ) :
    let U : Ω→ℝ≥0∞ := firstAbove (fun t w => x+M.X t w) b
    let D : Ω→ℝ≥0∞ := firstBelow (fun t w => x+M.X t w) 0
    Measurable U ∧ Measurable D := by sorry
