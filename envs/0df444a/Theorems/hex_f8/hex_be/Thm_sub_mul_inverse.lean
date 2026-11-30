-- Prove2me | Theorems.hex_f8.hex_be.Thm_sub_mul_inverse
-- name    : sub_mul_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:11:48.92599+00:00
-- url     : https://prove2.me/theorems/f8bedfed-fb6f-5b87-a956-8f1595aaede7
-- title:
--   sub mul inverse: sub mul inverse
-- statement:
--   The sub mul inverse construction uses the sub mul inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4530-L4531
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4530-L4531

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
omit [CompleteSpace E]

theorem sub_mul_inverse (hW : IsUnit (1 - W)) : (1 - W) * Ring.inverse (1 - W) = 1 := by sorry
