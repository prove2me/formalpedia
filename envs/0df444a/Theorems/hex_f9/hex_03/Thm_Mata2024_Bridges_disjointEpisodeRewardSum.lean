-- Prove2me | Theorems.hex_f9.hex_03.Thm_Mata2024_Bridges_disjointEpisodeRewardSum
-- name    : Mata2024.Bridges.disjointEpisodeRewardSum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:44:06.390323+00:00
-- url     : https://prove2.me/theorems/f9037c0f-9028-5af4-add1-9d896b567566
-- title:
--   disjointEpisodeRewardSum
-- statement:
--   Sum the real expectations of bounded rewards over pairwise disjoint episodes.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false
open scoped Classical

theorem Mata2024.Bridges.disjointEpisodeRewardSum {A : Type} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (H : A→ℝ) (hmH : Measurable H) (C : ℝ)
    (hH : ∀ a,0≤H a ∧ H a≤C) (S : ℕ→Set A) (hmS : ∀ n,MeasurableSet (S n))
    (hD : ∀ᵐ a ∂μ, ∀ i j,a∈S i → a∈S j → i=j)
    (hSum : Summable (fun n => ∫ a,(S n).indicator H a ∂μ)) :
    (∫ a,(⋃ n,S n).indicator H a ∂μ) = ∑' n, ∫ a,(S n).indicator H a ∂μ := by sorry
