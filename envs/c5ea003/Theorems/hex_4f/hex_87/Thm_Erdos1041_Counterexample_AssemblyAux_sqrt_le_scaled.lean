-- Prove2me | Theorems.hex_4f.hex_87.Thm_Erdos1041_Counterexample_AssemblyAux_sqrt_le_scaled
-- name    : Erdos1041.Counterexample.AssemblyAux.sqrt_le_scaled
-- status  : Proved
-- author  : @willcook
-- created : 2026-09-27T19:18:00.52803+00:00
-- url     : https://prove2.me/theorems/4f877c25-2520-444d-b60c-0d9d9a8e0fed
-- title:
--   The quadratic error is bounded by the scaled radius
-- statement:
--   If r,e>0, δ≤r⁷e⁷(36/5)/10⁶, and 180r⁵e⁵≤M, then √(δ/M)≤re/5000.
-- source:
--   Lean source: https://github.com/wcook04/plectis-erdos-lean/blob/cc7e541cf2081c6fef5a5e377d52e365e33b01eb/ErdosProblems/Erdos1041/Counterexample/Assembly.lean#L54-L73
--   Construction by ani: https://www.erdosproblems.com/forum/thread/1041#post-8861
--   Related paper and provenance: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1041/erdos-1041-lemniscate-newton-flow.tex#L25-L99
--   Paper prior-art bibliography: https://github.com/wcook04/plectis-erdos/blob/551bae6dc6e732cf85172d66323c8d2bc77ba962/paper/1041/erdos-1041-lemniscate-newton-flow.tex#L1662-L1772
--   AI-assisted formalization in Will Cook's project; ani is credited for the degree-seven construction. Independent correspondence of the 1958 Problem 5 wording to this modern formulation is unrecorded.

import Definitions.hex_cb.hex_7a.Def_ErdosProblems_Erdos1041_Counterexample_Defs
import Definitions.hex_4f.hex_0a.Def_ErdosProblems_Erdos1041_Counterexample_BarrierAlgebra
import Definitions.hex_26.hex_ca.Def_ErdosProblems_Erdos1041_Counterexample_BarrierGraphs
import Definitions.hex_0a.hex_7e.Def_ErdosProblems_Erdos1041_Counterexample_BarrierSigns
import Definitions.hex_23.hex_d9.Def_ErdosProblems_Erdos1041_Counterexample_Bottleneck
import Definitions.hex_02.hex_b2.Def_ErdosProblems_Erdos1041_Counterexample_InstanceBarriers
import Definitions.hex_62.hex_c1.Def_ErdosProblems_Erdos1041_Counterexample_InstanceCritical
import Definitions.hex_4c.hex_30.Def_ErdosProblems_Erdos1041_Counterexample_InstanceConnectivity
import Mathlib
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

namespace Erdos1041.Counterexample.AssemblyAux
end Erdos1041.Counterexample.AssemblyAux

open Erdos1041
open Erdos1041.Counterexample
open Erdos1041.Counterexample.AssemblyAux
noncomputable section
open scoped ComplexConjugate ENNReal

open Erdos1041.Counterexample.AssemblyAux

theorem Erdos1041.Counterexample.AssemblyAux.sqrt_le_scaled {r e δ M : ℝ} (hr : 0 < r) (he : 0 < e)
    (hδ : δ ≤ r ^ 7 * e ^ 7 * (36 / 5 / 10 ^ 6))
    (hM : 180 * r ^ 5 * e ^ 5 ≤ M) :
    Real.sqrt (δ / M) ≤ r * e / 5000 := by sorry
