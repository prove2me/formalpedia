-- Prove2me | Theorems.hex_e8.hex_2c.Thm_Kyprianou_Ch09_AppellLane_smallRunningSup_ne_zero
-- name    : Kyprianou.Ch09.AppellLane.smallRunningSup_ne_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:29:23.959619+00:00
-- url     : https://prove2.me/theorems/e82ce8bd-a4b3-5e28-9101-8051f107f6c0
-- title:
--   Positive probability of a small exponential-horizon maximum
-- statement:
--   For paths starting at zero and right continuous there, every positive upper bound on the maximum is satisfied with positive probability under an independent positive-rate outer exponential horizon.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

/-- An exponential outer survival law suffices for every positive
neighbourhood of zero to have positive mass under the running-supremum law. -/

theorem Kyprianou.Ch09.AppellLane.smallRunningSup_ne_zero {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (f : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q)
    (hrc : ∀ᵐ w ∂P, ContinuousAt (fun s : ℝ≥0 => f s w) 0 ∧ f 0 w = 0)
    (hexp : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (a : ℝ) (ha : 0 < a) :
    (P.prod ν) {p | sSup ((fun s : ℝ≥0 => f s p.1) ''
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2}) < a} ≠ 0 := by sorry
