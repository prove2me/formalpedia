-- Prove2me | Theorems.hex_f3.hex_a3.Thm_Noba2021_Bridges_interiorAeNonnegativeBoundary
-- name    : Noba2021.Bridges.interiorAeNonnegativeBoundary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:35:52.844696+00:00
-- url     : https://prove2.me/theorems/f3a3a7df-19ca-5ac5-a098-2fe47e067bc9
-- title:
--   Nonnegative boundary by continuous approach from the full-measure interior
-- statement:
--   A strictly negative boundary value would give a one-sided interval of negative values with positive Lebesgue measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.interiorAeNonnegativeBoundary (g : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hc : ContinuousAt g a)
    (h : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), 0 ≤ g x) :
    0 ≤ g a := by sorry
