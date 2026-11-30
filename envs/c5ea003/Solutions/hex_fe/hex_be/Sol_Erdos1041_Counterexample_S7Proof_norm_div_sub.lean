-- Prove2me | solution 1 for Erdos1041.Counterexample.S7Proof.norm_div_sub
-- status  : ACCEPTED   (prove)
-- author  : @willcook
-- created : 2026-09-28T00:23:37.167849+00:00
-- url     : https://prove2.me/submissions/2d68995e-27d7-4d7d-b26e-0f1b094c3c56

import Definitions.hex_cb.hex_7a.Def_ErdosProblems_Erdos1041_Counterexample_Defs
import Definitions.hex_4f.hex_0a.Def_ErdosProblems_Erdos1041_Counterexample_BarrierAlgebra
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

/-!
The namespace `S7Proof` keeps the barrier lemmas separate from the shared
definitions in `Defs.lean`.  These lemmas are consumed by
`InstanceBarriers.lean` and belong to the successfully checked counterexample
dependency chain.
-/
noncomputable section

open scoped ComplexConjugate

namespace Erdos1041.Counterexample.S7Proof
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
end Erdos1041.Counterexample.S7Proof

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
open Erdos1041 in
open Erdos1041.Counterexample in
open Erdos1041.Counterexample.S7Proof in
theorem solution (z a : ℂ) (k : ℝ) (hk : 0 < k) :
    ‖z / (k : ℂ) - a‖ = ‖z - (k : ℂ) * a‖ / k := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  have hid : z / (k : ℂ) - a = (z - (k : ℂ) * a) / (k : ℂ) := by
    field_simp [hk']
    <;> ring
  rw [hid, norm_div]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
