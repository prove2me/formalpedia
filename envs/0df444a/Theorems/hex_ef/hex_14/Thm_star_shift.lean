-- Prove2me | Theorems.hex_ef.hex_14.Thm_star_shift
-- name    : star_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:13:57.264194+00:00
-- url     : https://prove2.me/theorems/ef14fba1-b864-59da-9833-4ac286030274
-- title:
--   star shift: star shift
-- statement:
--   `star S = S*` (the star operation on bounded operators is the adjoint).
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L129-L129
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L129-L129

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem star_shift : star shift = shiftAdj := by sorry
