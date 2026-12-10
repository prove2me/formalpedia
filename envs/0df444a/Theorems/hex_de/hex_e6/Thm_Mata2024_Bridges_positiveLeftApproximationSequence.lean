-- Prove2me | Theorems.hex_de.hex_e6.Thm_Mata2024_Bridges_positiveLeftApproximationSequence
-- name    : Mata2024.Bridges.positiveLeftApproximationSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:04:38.199561+00:00
-- url     : https://prove2.me/theorems/dee69a36-1ecf-5045-a57b-5542ddb26efe
-- title:
--   PositiveLeftApproximationSequence
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open Set Filter
open scoped Topology
set_option autoImplicit false

theorem Mata2024.Bridges.positiveLeftApproximationSequence (a : ℝ) (ha : 0 < a) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ (∀ n, b n < a) ∧ Monotone b ∧
      Tendsto b atTop (𝓝 a) := by sorry
