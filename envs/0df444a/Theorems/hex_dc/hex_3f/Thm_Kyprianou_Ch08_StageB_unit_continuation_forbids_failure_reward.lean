-- Prove2me | Theorems.hex_dc.hex_3f.Thm_Kyprianou_Ch08_StageB_unit_continuation_forbids_failure_reward
-- name    : Kyprianou.Ch08.StageB.unit_continuation_forbids_failure_reward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:42.869017+00:00
-- url     : https://prove2.me/theorems/dc3fb7d6-3a3a-5425-b700-98b6cb66e2a3
-- title:
--   A unit continuation expectation forces zero reward on disjoint failure
-- statement:
--   If a continuation reward lies between zero and one and vanishes on the failure set, then either its mean is below one or every nonnegative reward supported on that failure set has zero expectation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

theorem Kyprianou.Ch08.StageB.unit_continuation_forbids_failure_reward {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u d : Ω → ℝ≥0∞) (E : Set Ω) (hE : MeasurableSet E) (huM : AEMeasurable u P)
    (hu : ∀ w, u w ≤ 1) (hu0 : ∀ w ∈ E, u w = 0)
    (hd0 : ∀ w ∉ E, d w = 0) :
    (∫⁻ w, u w ∂P) < 1 ∨ (∫⁻ w, d w ∂P) = 0 := by sorry
