-- Prove2me | Theorems.hex_ec.hex_5b.Thm_star_opX
-- name    : star_opX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:43:27.569134+00:00
-- url     : https://prove2.me/theorems/ec5b6d57-3c33-52b0-beaa-64115a7cabf7
-- title:
--   star op X: star op X
-- statement:
--   `X` is skew-adjoint.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L165-L177
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L165-L177

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ENNReal

theorem star_opX (k : ℝ) : star (opX k) = -opX k := by sorry
