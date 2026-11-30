-- Prove2me | Theorems.hex_6c.hex_55.Thm_Erdos1041_Counterexample_S7Proof_G1_negative_near
-- name    : Erdos1041.Counterexample.S7Proof.G1_negative_near
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T20:29:18.912805+00:00
-- url     : https://prove2.me/theorems/6c558e72-97f4-4ddd-a5dc-e1863d9f6b8b
-- title:
--   First barrier is negative near the critical center
-- statement:
--   Inside the open disk of radius 1/1000 about the explicitly defined center, G₁(w)<0.
-- source:
--   Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/cc7e541cf2081c6fef5a5e377d52e365e33b01eb/ErdosProblems/Erdos1041/Counterexample/BarrierSigns.lean#L23-L30
--   Construction by ani: https://www.erdosproblems.com/forum/thread/1041#post-8861
--   Related paper and provenance: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1041/erdos-1041-lemniscate-newton-flow.tex#L25-L99
--   Paper prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1041/erdos-1041-lemniscate-newton-flow.tex#L1662-L1772
--   AI-assisted formalization in Will Cook's project; ani is credited for the degree-seven construction. Independent correspondence of the 1958 Problem 5 wording to this modern formulation is unrecorded.

import Definitions.hex_cb.hex_7a.Def_ErdosProblems_Erdos1041_Counterexample_Defs
import Definitions.hex_4f.hex_0a.Def_ErdosProblems_Erdos1041_Counterexample_BarrierAlgebra
import Definitions.hex_26.hex_ca.Def_ErdosProblems_Erdos1041_Counterexample_BarrierGraphs
import Definitions.hex_0a.hex_7e.Def_ErdosProblems_Erdos1041_Counterexample_BarrierSigns
import Mathlib
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! External source: ani, erdosproblems.com forum thread 1041, 7 Sept 2026.
Explicit separating barriers replacing the Riemann-Hurwitz step of Lemma 2.1, at `s = 10⁻⁶`. -/

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

open Erdos1041.Counterexample.S7Proof

theorem Erdos1041.Counterexample.S7Proof.G1_negative_near (w : ℂ) (hw : ‖w - centre‖ < 1 / 1000) : G1 w < 0 := by sorry
