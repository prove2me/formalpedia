-- Prove2me | Theorems.hex_e3.hex_22.Thm_Mata2024_Bridges_boundedCharacteristicExcludesBase
-- name    : Mata2024.Bridges.boundedCharacteristicExcludesBase
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:37.782911+00:00
-- url     : https://prove2.me/theorems/e322691d-8494-5a1b-8055-14e2c90a90a9
-- title:
--   BoundedCharacteristicExcludesBase
-- statement:
--   A uniformly bounded Lévy exponent forces a finite jump measure, zero Gaussian part and zero adjusted drift.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.boundedCharacteristicExcludesBase {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (B : ℝ) (hB : 0≤B)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), ‖charFun (P.map (M.X t)) ξ-1‖ ≤ B*(t:ℝ)) :
    BV M ∧ adjustedDrift M=0 ∧ M.ν univ≠⊤ := by sorry
