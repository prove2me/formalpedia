-- Prove2me | Theorems.hex_f3.hex_cf.Thm_Mata2024_Bridges_switchFirstHeadLaw
-- name    : Mata2024.Bridges.switchFirstHeadLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.328572+00:00
-- url     : https://prove2.me/theorems/f3cf9198-7884-5394-89c9-633a74507707
-- title:
--   Switch First Head Law
-- statement:
--   Switch First Head Law. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstHeadLaw {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j : E) (hij : i ≠ j) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let μ := (ENNReal.ofReal (S.rate i j / exitRate S i) • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    let T : Set Ω := {ω | S.state 1 ω = j}
    let H (ω : Ω) : ℝ≥0×(ℝ≥0→ℝ)×ℝ := (S.hold 0 ω,S.driver (0,i) ω,S.mark (0,i,j) ω)
    ((S.Pmap i).restrict T).map H = μ := by sorry
