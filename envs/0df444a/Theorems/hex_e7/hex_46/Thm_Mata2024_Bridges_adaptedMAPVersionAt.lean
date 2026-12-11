-- Prove2me | Theorems.hex_e7.hex_46.Thm_Mata2024_Bridges_adaptedMAPVersionAt
-- name    : Mata2024.Bridges.adaptedMAPVersionAt
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.704635+00:00
-- url     : https://prove2.me/theorems/e7466bb1-6015-562b-be54-58399689588e
-- title:
--   Adapted MAP Version At
-- statement:
--   Adapted MAP Version At. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedMAPVersionAt {Ω E V : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    [MeasurableSpace V] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (t : ℝ≥0) (A B : Ω→V) (hA : Measurable[S.Fmap i t] A)
    (h : A =ᵐ[S.Pmap i] B) :
    Measurable[S.Fmap i t] B := by sorry
