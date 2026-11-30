-- Prove2me | Theorems.hex_fa.hex_ee.Thm_Annulus_inner_J_frame
-- name    : Annulus.inner_J_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:49.358245+00:00
-- url     : https://prove2.me/theorems/faee82d3-33b8-5963-9e2d-a640503e485d
-- title:
--   Annulus: inner J frame
-- statement:
--   In the frame `(n₀, J n₀)`, `⟪J a, b⟫` is a `2 × 2` determinant.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L32-L37
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L32-L37

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.inner_J_frame {n0 : Plane} (hn0 : ‖n0‖ = 1) (a b : Plane) :
    inner ℝ (J a) b =
      inner ℝ a n0 * inner ℝ b (J n0) - inner ℝ a (J n0) * inner ℝ b n0 := by sorry
