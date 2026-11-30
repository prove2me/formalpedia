-- Prove2me | Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
-- name    : ErdosPaperI.FiniteLP.toE_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:42:36.073415+00:00
-- url     : https://prove2.me/theorems/fcdbeff6-8530-5b9a-aeb8-9104016c5172
-- title:
--   Finite LP: to E apply
-- statement:
--   The Finite LP construction uses the to E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L43-L43
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/FiniteLPDuality.lean#L43-L43

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
open Finset
open FiniteLP

theorem ErdosPaperI.FiniteLP.toE_apply {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : toE f i = f i := by sorry

alias «FiniteLP».«toE_apply» := ErdosPaperI.FiniteLP.toE_apply

attribute [defeq] ErdosPaperI.FiniteLP.toE_apply
