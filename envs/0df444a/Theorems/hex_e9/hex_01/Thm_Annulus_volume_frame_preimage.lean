-- Prove2me | Theorems.hex_e9.hex_01.Thm_Annulus_volume_frame_preimage
-- name    : Annulus.volume_frame_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:09:20.329788+00:00
-- url     : https://prove2.me/theorems/e901d2c8-3f82-56d1-90e0-c0534c6b4812
-- title:
--   Annulus: volume frame preimage
-- statement:
--   The Annulus construction uses the volume frame preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L175-L178
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L175-L178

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

theorem Annulus.volume_frame_preimage (c e : Plane) (he : ‖e‖ = 1) (S : Set Plane) :
    volume (frame c e ⁻¹' S) = volume S := by sorry
