-- Prove2me | Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
-- name    : Nikodym.MultiQuad.conj_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:16.418033+00:00
-- url     : https://prove2.me/theorems/f5effff3-1686-5191-a624-adf4aee81e4c
-- title:
--   Multi Quad: conj one
-- statement:
--   Blueprint K02: `τ₁` is the identity.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L286-L288
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L286-L288

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_one (r : Fin m → ℕ) : conj r 1 = RingHom.id (Order r) := by sorry
