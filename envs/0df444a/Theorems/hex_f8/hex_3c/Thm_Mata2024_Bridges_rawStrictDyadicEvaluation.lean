-- Prove2me | Theorems.hex_f8.hex_3c.Thm_Mata2024_Bridges_rawStrictDyadicEvaluation
-- name    : Mata2024.Bridges.rawStrictDyadicEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:51:11.578175+00:00
-- url     : https://prove2.me/theorems/f83c4f7c-5fbc-5a0d-b8c4-18b7a25ac01d
-- title:
--   RawStrictDyadicEvaluation
-- statement:
--   Exact Lean-checked support for the regime-switching proof.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawStrictDyadicEvaluation {U : Type} [MeasurableSpace U] (A : ℝ≥0→U→ℝ) (hmA : ∀ t, Measurable (A t)) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^n)+1
    Measurable (fun z : ℝ≥0×U => limUnder atTop (fun n => A (d n (C n z.1)) z.2)) := by sorry
