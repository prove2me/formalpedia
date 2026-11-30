-- Prove2me | Theorems.hex_fb.hex_1b.Thm_star_inverse
-- name    : star_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:21:35.719019+00:00
-- url     : https://prove2.me/theorems/fb1b96be-2621-5efa-b6e8-598e4bcb3b17
-- title:
--   star inverse: star inverse
-- statement:
--   The star inverse construction uses the star inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4566-L4568
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4566-L4568

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {W : E →L[ℂ] E}

theorem star_inverse (hWu : W ∈ unitary (E →L[ℂ] E)) (hW : IsUnit (1 - W)) :
    star (Ring.inverse (1 - W)) = -(Ring.inverse (1 - W) * W) := by sorry
