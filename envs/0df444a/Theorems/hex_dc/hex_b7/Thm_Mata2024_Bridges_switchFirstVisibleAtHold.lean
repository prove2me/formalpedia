-- Prove2me | Theorems.hex_dc.hex_b7.Thm_Mata2024_Bridges_switchFirstVisibleAtHold
-- name    : Mata2024.Bridges.switchFirstVisibleAtHold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.431187+00:00
-- url     : https://prove2.me/theorems/dcb7cc0b-895d-5d48-b38d-73b48448766b
-- title:
--   Switch First Visible At Hold
-- statement:
--   Switch First Visible At Hold. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstVisibleAtHold {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      let T := S.hold 0 ω
      S.H T ω = S.state 1 ω ∧
        S.X T ω = S.driver (0,i) ω T+S.mark (0,i,S.state 1 ω) ω := by sorry
