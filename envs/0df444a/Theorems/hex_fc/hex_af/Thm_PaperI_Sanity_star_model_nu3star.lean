-- Prove2me | Theorems.hex_fc.hex_af.Thm_PaperI_Sanity_star_model_nu3star
-- name    : PaperI.Sanity.star_model_nu3star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:09:09.302237+00:00
-- url     : https://prove2.me/theorems/fcafc14d-512c-4808-a017-723aed00325a
-- title:
--   Sanity: star model nu3star
-- statement:
--   The Sanity construction uses the star model nu3star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L158-L159
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L158-L159

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.star_model_nu3star : (Split.ofEquiv star eStar).nu3star = 0 := by sorry
