-- Prove2me | Theorems.hex_ff.hex_c9.Thm_AvramDividend_Classical_avram_locmoll_crossing_weighted_difference_limit
-- name    : AvramDividend.Classical.avram_locmoll_crossing_weighted_difference_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:37:10.616496+00:00
-- url     : https://prove2.me/theorems/ffc92a7e-4ae1-412d-a539-478b920b435c
-- title:
--   Bounded weighted strict crossing sum tends to zero by right continuity
-- statement:
--   For a monotone fine grid, the unique strict crossing error is bounded by twice the global function bound and tends to zero.
-- source:
--   Avram local verification crossing correction

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_crossing_weighted_difference_limit
    (u : ℕ → ℕ → ℝ≥0) (hu : ∀ n, Monotone (u n)) (θ : ℝ≥0)
    (N : ℕ → ℕ)
    (hmesh : ∀ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N n),
      u n i < θ → θ < u n (i+1) → dist (u n (i+1)) θ < d)
    (Y E A : ℝ≥0 → ℝ) (f : ℝ → ℝ)
    (hY : ContinuousWithinAt Y (Ici θ) θ)
    (hE : ContinuousWithinAt E (Ici θ) θ)
    (he : ∀ r, 0 ≤ E r ∧ E r ≤ 1)
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ a, |f a| ≤ M)
    (hLip : ∀ a b, |f a - f b| ≤ K * |a-b|) :
    let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (N n),
      if u n i < θ ∧ θ < u n (i+1) then
        E θ * f (A (u n i)+Y θ) -
          E (u n (i+1)) * f (A (u n i)+Y (u n (i+1))) else 0
    (∀ n, |S n| ≤ 2*M) ∧ Tendsto S atTop (𝓝 0) := by sorry
