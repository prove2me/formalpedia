-- Prove2me | Theorems.hex_f8.hex_79.Thm_Kyprianou_Ch04_exercise45AtomicWindowRestrictV1
-- name    : Kyprianou.Ch04.exercise45AtomicWindowRestrictV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:23:06.636956+00:00
-- url     : https://prove2.me/theorems/f8790026-7133-4576-8f03-0b171c3da938
-- title:
--   Restricting a finite unit-atom measure filters its atoms
-- statement:
--   Restricting a finite unit-atom measure filters its atoms
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- Restricting a finite unit-atom measure filters its finite atom set. -/
theorem Kyprianou.Ch04.exercise45AtomicWindowRestrictV1 (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hF : μ = ∑ p ∈ F, Measure.dirac p)
    (R : Set (ℝ × ℝ)) (hR : MeasurableSet R) :
    μ.restrict R = ∑ p ∈ F.filter (fun p => p ∈ R), Measure.dirac p := by
  sorry
