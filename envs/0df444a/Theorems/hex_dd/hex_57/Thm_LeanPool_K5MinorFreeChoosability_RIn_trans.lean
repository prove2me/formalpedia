-- Prove2me | Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans
-- name    : LeanPool.K5MinorFreeChoosability.RIn.trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T02:09:39.12942+00:00
-- url     : https://prove2.me/theorems/dd578446-eaf4-49fb-9c53-881c238a3bb4
-- title:
--   RIn: trans
-- statement:
--   The RIn construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Reach.lean#L53-L54
-- source:
--   https://github.com/jtraverso/alon-tarsi-choosability/blob/4ab98b11f340ea2160b34d0b57ef7102452b98cc/LeanPool/K5MinorFreeChoosability/Reach.lean#L53-L54

module
public import Definitions.hex_b8.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Basic
public import Mathlib
public import Definitions.hex_36.hex_21.Def_LeanPool_K5MinorFreeChoosability_Reach
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
variable {W : Type*}
open LeanPool.K5MinorFreeChoosability.RIn
variable {G G' : SimpleGraph W} {s t : Set W} {a b c : W}

theorem LeanPool.K5MinorFreeChoosability.RIn.trans (h₁ : RIn G s a b) (h₂ : RIn G s b c) : RIn G s a c := by sorry
