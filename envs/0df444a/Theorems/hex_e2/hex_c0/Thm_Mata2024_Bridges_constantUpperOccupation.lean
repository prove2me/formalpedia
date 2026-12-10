-- Prove2me | Theorems.hex_e2.hex_c0.Thm_Mata2024_Bridges_constantUpperOccupation
-- name    : Mata2024.Bridges.constantUpperOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:16:45.253847+00:00
-- url     : https://prove2.me/theorems/e2c0a688-7cc7-5fae-9bbe-33211778e58c
-- title:
--   Discounted occupation before the upper-reflected exit
-- statement:
--   The discounted occupation of the constant payoff is the deficit of the exit-time Laplace transform divided by the discount, without a smoothness assumption.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_bf.hex_e7.Thm_Noba2021_Bridges_exitDiscountFromTimeOccupation
import Theorems.hex_85.hex_bf.Thm_Noba2021_Bridges_upperReflectedDiscountIntegrable

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.constantUpperOccupation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (θ b x : ℝ) (hθ : 0 < θ) :
    Hres M θ b (fun _ => 1) x = (1-∫ ω, disc θ (strictBelow (upper M b x) 0 ω) ∂P)/θ := by sorry
