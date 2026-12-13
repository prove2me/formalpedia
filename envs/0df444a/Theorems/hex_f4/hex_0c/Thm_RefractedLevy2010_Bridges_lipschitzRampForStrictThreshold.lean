-- Prove2me | Theorems.hex_f4.hex_0c.Thm_RefractedLevy2010_Bridges_lipschitzRampForStrictThreshold
-- name    : RefractedLevy2010.Bridges.lipschitzRampForStrictThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:21:56.194894+00:00
-- url     : https://prove2.me/theorems/f40ca226-6a6e-5578-86a1-b774560e837d
-- title:
--   Bounded Lipschitz ramps approximating strict threshold feedback
-- statement:
--   Clipped linear ramps are monotone, bounded by one, and converge pointwise to the strict-threshold indicator, including at the threshold.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Filter
open scoped Topology NNReal

theorem RefractedLevy2010.Bridges.lipschitzRampForStrictThreshold (b : ℝ) :
    ∃ r : ℕ → ℝ → ℝ,
      (∀ n, Continuous (r n)) ∧ (∀ n, Monotone (r n)) ∧
      (∀ n z, 0 ≤ r n z ∧ r n z ≤ 1) ∧
      (∀ n x y, |r n x - r n y| ≤ ((n : ℝ)+1) * |x-y|) ∧
      ∀ z, Tendsto (fun n => r n z) atTop (𝓝 (if b < z then (1 : ℝ) else 0))  := by sorry
