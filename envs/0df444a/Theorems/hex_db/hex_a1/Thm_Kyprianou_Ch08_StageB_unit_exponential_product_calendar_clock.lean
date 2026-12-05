-- Prove2me | Theorems.hex_db.hex_a1.Thm_Kyprianou_Ch08_StageB_unit_exponential_product_calendar_clock
-- name    : Kyprianou.Ch08.StageB.unit_exponential_product_calendar_clock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:58:47.309912+00:00
-- url     : https://prove2.me/theorems/dba1c85c-4d63-540b-8ff5-1c4b59c5e642
-- title:
--   A common product-space clock for all positive calendar rates
-- statement:
--   Given a real process and an independent unit exponential observation E on a product space, the extended family of clocks from E/p at each positive rate p is measurable, has the correct exponential survival probability, and is independent of every finite-dimensional process probe. No different process copies or probability spaces are required for different rates.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- One independent exponential observation provides all calendar
rates on the same probability space and is independent of the finite
dimensional tests of the lifted process at every positive rate. -/

theorem Kyprianou.Ch08.StageB.unit_exponential_product_calendar_clock {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (p : ℝ) (hp : 0 < p) :
    let Q := P.prod (expMeasure 1)
    let e : Ω × ℝ → ℝ≥0 := fun z => (z.2 / p).toNNReal
    Measurable e ∧
    (∀ t : ℝ≥0, Q {z | t < e z} = ENNReal.ofReal (Real.exp (-p * (t : ℝ)))) ∧
    (∀ (m : ℕ) (times : Fin m → ℝ≥0) (A : Fin m → Set ℝ) (B : Set ℝ≥0),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | e z ∈ B ∧ ∀ i, X (times i) z.1 ∈ A i} =
        Q {z | e z ∈ B} * Q {z | ∀ i, X (times i) z.1 ∈ A i}) := by sorry
