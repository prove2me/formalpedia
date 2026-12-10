-- Prove2me | Theorems.hex_e3.hex_43.Thm_Mata2024_Bridges_alternatingWidthRenewalContinuity
-- name    : Mata2024.Bridges.alternatingWidthRenewalContinuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:44:29.739339+00:00
-- url     : https://prove2.me/theorems/e34329c7-286d-5ffd-816b-09671990498c
-- title:
--   alternatingWidthRenewalContinuity
-- statement:
--   The actual renewal multipliers are right-continuous in the barrier width.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ea.hex_ba.Thm_Noba2021_Bridges_lowerExitDiscountRightContinuous
import Theorems.hex_60.hex_b5.Thm_Noba2021_Bridges_drawdownDiscountRightLevelContinuous
import Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.alternatingWidthRenewalContinuity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x a : ℝ) (hq : 0<q) (ha : 0<a) :
    let den (b : ℝ) := 1-nu M q b*nuX M q 0 b
    let l (b : ℝ) := nuX M q x b / den b
    let r (b : ℝ) := nuX M q x b*nu M q b / den b
    0 < den a ∧
    Tendsto (fun ε : ℝ => l (a+ε)) (𝓝[>]0) (𝓝 (l a)) ∧
    Tendsto (fun ε : ℝ => r (a+ε)) (𝓝[>]0) (𝓝 (r a)) := by sorry
