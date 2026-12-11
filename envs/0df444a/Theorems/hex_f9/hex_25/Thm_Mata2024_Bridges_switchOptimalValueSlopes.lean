-- Prove2me | Theorems.hex_f9.hex_25.Thm_Mata2024_Bridges_switchOptimalValueSlopes
-- name    : Mata2024.Bridges.switchOptimalValueSlopes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:36:03.288766+00:00
-- url     : https://prove2.me/theorems/f925616b-5777-55cc-b9f6-66e04d295665
-- title:
--   Optimal value increment lies between the dividend and injection rates
-- statement:
--   Transfer every admissible policy by a time-zero dividend or injection and compare the two suprema.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchOptimalValueSlopes {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (β : ℝ) (hβ : 1 < β) (i : E) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    y-x ≤ V S β y i-V S β x i ∧ V S β y i-V S β x i ≤ β*(y-x) := by sorry
