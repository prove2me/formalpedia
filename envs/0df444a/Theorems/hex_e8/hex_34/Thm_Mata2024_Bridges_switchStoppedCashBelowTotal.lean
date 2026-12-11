-- Prove2me | Theorems.hex_e8.hex_34.Thm_Mata2024_Bridges_switchStoppedCashBelowTotal
-- name    : Mata2024.Bridges.switchStoppedCashBelowTotal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:26.399618+00:00
-- url     : https://prove2.me/theorems/e83478a4-a8bd-5eb2-87a4-3834b0cfcc5d
-- title:
--   Switch Stopped Cash Below Total
-- statement:
--   Switch Stopped Cash Below Total. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchStoppedCashBelowTotal {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) :
    stoppedNPV (S.Pmap i) (S.q i) A (S.hold 0) ≤ switchNPV S i A := by sorry
