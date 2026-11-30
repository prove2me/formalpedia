-- Prove2me | Theorems.hex_e1.hex_99.Thm_Annulus_Plank_ang_ne_zero_iff
-- name    : Annulus.Plank.ang_ne_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:13.265191+00:00
-- url     : https://prove2.me/theorems/e19901d7-4029-5038-b790-18148930686c
-- title:
--   Plank: ang ne zero iff
-- statement:
--   The Plank construction uses the ang ne zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L136-L151
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Geometry.lean#L136-L151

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

theorem Annulus.Plank.ang_ne_zero_iff (P Q : Plank) : P.ang Q ≠ 0 ↔ inner ℝ (J P.n) Q.n ≠ 0 := by sorry
