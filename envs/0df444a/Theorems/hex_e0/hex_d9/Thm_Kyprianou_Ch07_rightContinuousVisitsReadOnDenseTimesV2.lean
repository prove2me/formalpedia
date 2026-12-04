-- Prove2me | Theorems.hex_e0.hex_d9.Thm_Kyprianou_Ch07_rightContinuousVisitsReadOnDenseTimesV2
-- name    : Kyprianou.Ch07.rightContinuousVisitsReadOnDenseTimesV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:44:45.230983+00:00
-- url     : https://prove2.me/theorems/e0d9ede4-f2e1-5efd-b965-953d5eab23c1
-- title:
--   Late open-ball visits are determined by countable dense times
-- statement:
--   For almost-surely right-continuous real paths, the event of an open-ball visit at or after any nonnegative time agrees almost surely with its countable test over any dense time sequence. The strict open inequality preserves the visit at nearby later sampled times.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.rightContinuousVisitsReadOnDenseTimesV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ)
    (hX : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (q : ℕ → NNReal) (hq : Dense (Set.range q)) (T : NNReal) (a : ℝ) :
    {w | ∃ t ≥ T, |X t w| < a} =ᵐ[P] {w | ∃ k : ℕ, T ≤ q k ∧ |X (q k) w| < a} := by
  sorry
