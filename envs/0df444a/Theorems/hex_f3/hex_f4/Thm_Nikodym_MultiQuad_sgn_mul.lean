-- Prove2me | Theorems.hex_f3.hex_f4.Thm_Nikodym_MultiQuad_sgn_mul
-- name    : Nikodym.MultiQuad.sgn_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:23.757519+00:00
-- url     : https://prove2.me/theorems/f3f488b2-7215-57cf-9f4c-93b5fe4fadf3
-- title:
--   Multi Quad: sgn mul
-- statement:
--   Blueprint K02: signs are multiplicative in the sign vector.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L167-L169
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L167-L169

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.sgn_mul (ε δ : Fin m → ℤˣ) (S : Finset (Fin m)) :
    sgn (ε * δ) S = sgn ε S * sgn δ S := by sorry
