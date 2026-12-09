-- Prove2me | Theorems.hex_ea.hex_47.Thm_Noba2021_Bridges_thresholdDiscountMixture
-- name    : Noba2021.Bridges.thresholdDiscountMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:50:39.969452+00:00
-- url     : https://prove2.me/theorems/ea474ef2-8a70-58e8-aaef-3cf947c3731f
-- title:
--   Two antitone reflected discounts interpolate to the candidate marginal cost
-- statement:
--   Choose a constant convex weight that gives the prescribed upper-end value and preserve monotonicity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.thresholdDiscountMixture (S W : ℝ → ℝ) (a β : ℝ) (hβ : 0 < β)
    (hS : Antitone S) (hW : Antitone W)
    (hrS : ∀ x, S x ∈ Icc 0 1) (hrW : ∀ x, W x ∈ Icc 0 1)
    (hs : S a ≤ 1/β) (hw : 1/β ≤ W a) :
    ∃ p ∈ Icc (0:ℝ) 1, let D := fun x => β*((1-p)*S x + p*W x)
      Antitone D ∧ D a = 1 ∧ ∀ x ≤ a, D x ∈ Icc 1 β := by sorry
