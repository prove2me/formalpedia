-- Prove2me | Theorems.hex_e6.hex_2b.Thm_Noba2021_Bridges_barrierThresholdContinuous
-- name    : Noba2021.Bridges.barrierThresholdContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:49:21.797916+00:00
-- url     : https://prove2.me/theorems/e62b98dc-ceb2-5bc2-bc4c-e93dff253a1a
-- title:
--   Continuous crossing characterises the threshold
-- statement:
--   Use antitonicity, the one-sided limits and continuity.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_70.hex_b0.Thm_Noba2021_Bridges_antitoneBarrierThreshold
import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierThresholdContinuous (f : ℝ → ℝ) (β : ℝ) (hβ : 1 < β)
    (hanti : AntitoneOn f (Ioi 0)) (hlim : Tendsto f atTop (𝓝 0))
    (hzero : Tendsto f (𝓝[>]0) (𝓝 1)) (hcont : ContinuousOn f (Ioi 0)) :
    let a := sInf {b : ℝ | 0 < b ∧ β*f b ≤ 1}
    0 < a ∧ β*f a = 1 := by sorry
