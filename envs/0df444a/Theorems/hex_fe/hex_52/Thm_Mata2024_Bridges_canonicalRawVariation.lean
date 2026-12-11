-- Prove2me | Theorems.hex_fe.hex_52.Thm_Mata2024_Bridges_canonicalRawVariation
-- name    : Mata2024.Bridges.canonicalRawVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:33.79645+00:00
-- url     : https://prove2.me/theorems/fe52a7f9-d066-5d7b-b521-a7f294bc6bcb
-- title:
--   Canonical Raw Variation
-- statement:
--   Canonical Raw Variation. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Mata2024.Bridges.canonicalRawVariation :
    ∃ V : ℝ≥0×(ℝ≥0 → ℝ) → ℝ≥0∞, Measurable V ∧
      ∀ (T : ℝ≥0) (Y : ℝ≥0 → ℝ), (∀ s, ContinuousWithinAt Y (Ici s) s) →
        V (T,Y) = eVariationOn Y (Icc 0 T) := by sorry
