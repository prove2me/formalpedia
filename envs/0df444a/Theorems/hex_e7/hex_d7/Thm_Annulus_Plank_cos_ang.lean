-- Prove2me | Theorems.hex_e7.hex_d7.Thm_Annulus_Plank_cos_ang
-- name    : Annulus.Plank.cos_ang
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:16:02.150981+00:00
-- url     : https://prove2.me/theorems/e7d7458a-ef6a-5727-af52-36391f89badf
-- title:
--   Plank: cos ang
-- statement:
--   The Plank construction uses the cos ang property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L262-L263
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Basic.lean#L262-L263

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
open Annulus.Plank

theorem Annulus.Plank.cos_ang (P Q : Plank) : Real.cos (P.ang Q) = |inner ℝ P.n Q.n| := by sorry
