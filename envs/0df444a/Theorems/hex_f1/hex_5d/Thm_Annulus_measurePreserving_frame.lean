-- Prove2me | Theorems.hex_f1.hex_5d.Thm_Annulus_measurePreserving_frame
-- name    : Annulus.measurePreserving_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:18.458409+00:00
-- url     : https://prove2.me/theorems/f15d86e9-8f54-5fc8-9be5-897bcdba5609
-- title:
--   Annulus: measure Preserving frame
-- statement:
--   The Annulus construction uses the measure Preserving frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L154-L173
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L154-L173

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

theorem Annulus.measurePreserving_frame (c e : Plane) (he : ‖e‖ = 1) :
    MeasurePreserving (frame c e) volume volume := by sorry
