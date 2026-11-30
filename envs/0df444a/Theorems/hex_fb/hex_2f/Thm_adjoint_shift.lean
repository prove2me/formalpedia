-- Prove2me | Theorems.hex_fb.hex_2f.Thm_adjoint_shift
-- name    : adjoint_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:40:06.808239+00:00
-- url     : https://prove2.me/theorems/fb2f713c-00df-5543-b4b7-17e9eb8c22b3
-- title:
--   adjoint shift: adjoint shift
-- statement:
--   The adjoint of the shift is the backward shift.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L117-L126
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L117-L126

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem adjoint_shift : ContinuousLinearMap.adjoint shift = shiftAdj := by sorry
