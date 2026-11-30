-- Prove2me | Theorems.hex_dd.hex_d2.Thm_Kyprianou_Ch04_exercise45FiniteStepJumpV1
-- name    : Kyprianou.Ch04.exercise45FiniteStepJumpV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:56:31.911568+00:00
-- url     : https://prove2.me/theorems/ddd2dcac-6f27-4586-a165-0e804563cec7
-- title:
--   Exact left jump of a finite affine step sum
-- statement:
--   Exact left jump of a finite affine step sum
-- source:
--   Kyprianou Chapter 2 and Exercise 4.5 canonical jump reconstruction

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal Topology Classical
set_option autoImplicit false

/-- A finite sum of marked steps plus a linear drift has the indicated exact jump. -/
theorem Kyprianou.Ch04.exercise45FiniteStepJumpV1 {ι : Type} (S : Finset ι) (τ : ι → ℝ) (a : ι → ℝ)
    (b : ℝ) (t : NNReal) (ht : 0 < t) :
    let f : NNReal → ℝ := fun s => b * (s : ℝ) + ∑ i ∈ S, if τ i ≤ (s : ℝ) then a i else 0
    ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) ∧
      f t - l = ∑ i ∈ S, if τ i = (t : ℝ) then a i else 0 := by
  sorry
