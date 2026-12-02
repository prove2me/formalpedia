-- Prove2me | Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
-- name    : Besicovitch.setEDist_empty_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:44.289917+00:00
-- url     : https://prove2.me/theorems/e4d0ab57-52fc-5436-ac5f-91e30bc73bb9
-- title:
--   Besicovitch: set EDist empty left
-- statement:
--   The Besicovitch construction uses the set EDist empty left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L41-L42
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean#L41-L42

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}

theorem Besicovitch.setEDist_empty_left (t : Set X) : setEDist ∅ t = ∞ := by sorry
