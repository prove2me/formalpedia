-- Prove2me | Theorems.hex_e1.hex_6d.Thm_Mata2024_Bridges_stieltjesCoordinateLeftLimit
-- name    : Mata2024.Bridges.stieltjesCoordinateLeftLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:31:21.238092+00:00
-- url     : https://prove2.me/theorems/e16d4e11-e6d6-5d1e-b7de-162a8fba4ad0
-- title:
--   Stieltjes Coordinate Left Limit
-- statement:
--   Stieltjes Coordinate Left Limit. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stieltjesCoordinateLeftLimit (A : StieltjesFunction ℝ) (f : ℝ≥0→ℝ)
    (h : ∀ t : ℝ≥0, A t = f t) (u : ℝ) (hu : 0 < u) :
    leftLim (fun s : ℝ => f s.toNNReal) u = leftLim A u := by sorry
