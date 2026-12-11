-- Prove2me | Theorems.hex_f7.hex_9d.Thm_Mata2024_Bridges_switchClippedObservation
-- name    : Mata2024.Bridges.switchClippedObservation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:26.038037+00:00
-- url     : https://prove2.me/theorems/f79df6e6-d8e1-579b-90fc-3a46b8014bf8
-- title:
--   Switch Clipped Observation
-- statement:
--   Switch Clipped Observation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchClippedObservation {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (u : ℝ≥0) :
    ∃ G : ℝ≥0×Ω→ℝ×E,
      Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (S.Fmap i u)] G ∧
      ∀ᵐ ω ∂S.Pmap i, ∀ t, G (t,ω) = (S.X (min u t) ω,S.H (min u t) ω) := by sorry
