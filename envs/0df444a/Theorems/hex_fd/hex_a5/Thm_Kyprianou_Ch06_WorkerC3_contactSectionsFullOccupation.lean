-- Prove2me | Theorems.hex_fd.hex_a5.Thm_Kyprianou_Ch06_WorkerC3_contactSectionsFullOccupation
-- name    : Kyprianou.Ch06.WorkerC3.contactSectionsFullOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:14:26.58579+00:00
-- url     : https://prove2.me/theorems/fda53e39-41c7-5c2b-932c-b8812fefd687
-- title:
--   Positive occupation from contact probabilities approaching one
-- statement:
--   If the contact probabilities on positive time-measure sets are bounded below by the probabilities of an increasing sequence of events with union of probability one, almost every path has positive contact occupation.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; Tonelli argument.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.contactSectionsFullOccupation {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure T) [SFinite ν]
    (C : Set (T × Ω)) (hC : MeasurableSet C)
    (G : ℕ → Set Ω) (hG : Monotone G) (hfull : P (⋃ n, G n) = 1)
    (U : ℕ → Set T) (hU : ∀ n, 0 < ν (U n))
    (hprob : ∀ n t, t ∈ U n → P (G n) ≤ P {w | (t,w) ∈ C}) :
    ∀ᵐ w ∂P, 0 < ν {t | (t,w) ∈ C} := by
  sorry
