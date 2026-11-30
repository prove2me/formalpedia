-- Prove2me | Theorems.hex_f2.hex_70.Thm_Annulus_inner_sq_add_inner_J_sq
-- name    : Annulus.inner_sq_add_inner_J_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:08.914443+00:00
-- url     : https://prove2.me/theorems/f270b298-a575-5e92-b1a7-438b0638dee1
-- title:
--   Annulus: inner sq add inner J sq
-- statement:
--   In the plane, `⟪x,y⟫² + ⟪Jx,y⟫² = ‖x‖²‖y‖²`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L88-L90
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L88-L90

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.inner_sq_add_inner_J_sq (x y : Plane) :
    inner ℝ x y ^ 2 + inner ℝ (J x) y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by sorry
