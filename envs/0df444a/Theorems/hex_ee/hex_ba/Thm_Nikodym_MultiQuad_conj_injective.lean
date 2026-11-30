-- Prove2me | Theorems.hex_ee.hex_ba.Thm_Nikodym_MultiQuad_conj_injective
-- name    : Nikodym.MultiQuad.conj_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:33.266983+00:00
-- url     : https://prove2.me/theorems/eeba811a-fbd3-44d3-8c4e-973cd33293c1
-- title:
--   Multi Quad: conj injective
-- statement:
--   Blueprint K02: conjugations are injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L297-L299
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L297-L299

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.conj_injective (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    Function.Injective (conj r ε) := by sorry
