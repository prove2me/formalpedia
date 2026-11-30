-- Prove2me | Theorems.hex_fc.hex_58.Thm_Annulus_abs_inner_le_norm_of_unit
-- name    : Annulus.abs_inner_le_norm_of_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:39.720326+00:00
-- url     : https://prove2.me/theorems/fc58a885-d8ff-5316-a0c5-e29a08bf064d
-- title:
--   Annulus: abs inner le norm of unit
-- statement:
--   The Annulus construction uses the abs inner le norm of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L42-L44
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cells.lean#L42-L44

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

theorem Annulus.abs_inner_le_norm_of_unit {a : Plane} (ha : ‖a‖ = 1) (x : Plane) :
    |inner ℝ x a| ≤ ‖x‖ := by sorry
