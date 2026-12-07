-- Prove2me | Theorems.hex_eb.hex_a5.Thm_Kyprianou_Ch10_Grey_first_observation_union_bound
-- name    : Kyprianou.Ch10.Grey.first_observation_union_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:57:32.189113+00:00
-- url     : https://prove2.me/theorems/eba54285-9aea-5307-940f-050d9152f9ac
-- title:
--   A first-observation union bound on countable grids
-- statement:
--   On finite ordered grids, isolate the latest time after excluding all previous observations. Bound its contribution using measurable past, then take the directed supremum over grids.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Max

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem Kyprianou.Ch10.Grey.first_observation_union_bound {Ω ι : Type*} [m : MeasurableSpace Ω]
    [LinearOrder ι] [Countable ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (past : ι → MeasurableSpace Ω) (hp : Monotone past) (hm : ∀ i, past i ≤ m)
    (A : ι → Set Ω) (D : Set Ω) (hA : ∀ i, @MeasurableSet Ω (past i) (A i))
    (hD : MeasurableSet D) (K : ℝ≥0∞)
    (h : ∀ i (B : Set Ω), @MeasurableSet Ω (past i) B → B ⊆ A i →
      μ (B ∩ D) ≤ K * μ B) :
    μ ((⋃ i, A i) ∩ D) ≤ K := by sorry
