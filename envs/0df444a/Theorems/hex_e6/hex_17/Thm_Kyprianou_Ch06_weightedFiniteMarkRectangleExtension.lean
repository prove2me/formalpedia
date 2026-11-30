-- Prove2me | Theorems.hex_e6.hex_17.Thm_Kyprianou_Ch06_weightedFiniteMarkRectangleExtension
-- name    : Kyprianou.Ch06.weightedFiniteMarkRectangleExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:19:08.210761+00:00
-- url     : https://prove2.me/theorems/e61790db-e68d-5e92-a468-d68d55cecedb
-- title:
--   Weighted finite mark rectangle extension
-- statement:
--   Equality on weighted finite mark rectangles implies equality of the corresponding restricted pushforward measures and hence all measurable mark-vector tests.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedFiniteMarkRectangleExtension {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] (k : Nat)
    (Y Z : Omega → Fin k → E) (hY : Measurable Y) (hZ : Measurable Z)
    (A B : Set Omega) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hrect : ∀ C : Fin k → Set E, (∀ i, MeasurableSet (C i)) →
      P (A ∩ {w | ∀ i, Y w i ∈ C i}) =
      P (B ∩ {w | ∀ i, Z w i ∈ C i})) :
    ∀ C : Set (Fin k → E), MeasurableSet C →
      P (A ∩ Y ⁻¹' C) = P (B ∩ Z ⁻¹' C) := by
  sorry
end Kyprianou.Ch06
