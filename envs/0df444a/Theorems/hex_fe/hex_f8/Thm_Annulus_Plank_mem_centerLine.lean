-- Prove2me | Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine
-- name    : Annulus.Plank.mem_centerLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:04.147602+00:00
-- url     : https://prove2.me/theorems/fef87fa7-46a2-54ac-a0db-e536f1439b4e
-- title:
--   Plank: mem center Line
-- statement:
--   The Plank construction uses the mem center Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L160-L161
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L160-L161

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
open Annulus.Plank

theorem Annulus.Plank.mem_centerLine {P : Plank} {x : Plane} : x ∈ P.centerLine ↔ inner ℝ x P.n = P.mid := by sorry
