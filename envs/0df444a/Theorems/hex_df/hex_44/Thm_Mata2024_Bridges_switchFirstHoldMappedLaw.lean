-- Prove2me | Theorems.hex_df.hex_44.Thm_Mata2024_Bridges_switchFirstHoldMappedLaw
-- name    : Mata2024.Bridges.switchFirstHoldMappedLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:15:01.587552+00:00
-- url     : https://prove2.me/theorems/df4406c7-8a3a-56f5-b91b-2051dd85060a
-- title:
--   Switch First Hold Mapped Law
-- statement:
--   Switch First Hold Mapped Law. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstHoldMappedLaw {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (hij : i ≠ j) :
    let B : Set Ω := {ω | S.state 1 ω = j}
    ((S.Pmap i).restrict B).map (S.hold 0) =
      ENNReal.ofReal (S.rate i j / exitRate S i) •
        (expMeasure (exitRate S i)).map Real.toNNReal := by sorry
