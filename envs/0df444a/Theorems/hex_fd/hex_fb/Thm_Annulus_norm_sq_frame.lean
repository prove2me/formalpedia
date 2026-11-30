-- Prove2me | Theorems.hex_fd.hex_fb.Thm_Annulus_norm_sq_frame
-- name    : Annulus.norm_sq_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:51.197573+00:00
-- url     : https://prove2.me/theorems/fdfb04cb-8925-465f-84db-601685ce88f1
-- title:
--   Annulus: norm sq frame
-- statement:
--   The Annulus construction uses the norm sq frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L53-L57
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L53-L57

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.norm_sq_frame {e : Plane} (he : ‖e‖ = 1) (x : Plane) :
    ‖x‖ ^ 2 = inner ℝ x e ^ 2 + inner ℝ x (J e) ^ 2 := by sorry
