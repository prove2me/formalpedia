-- Prove2me | Theorems.hex_f3.hex_11.Thm_Nikodym_MultiQuad_sgn_mul_sgn
-- name    : Nikodym.MultiQuad.sgn_mul_sgn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:17.270477+00:00
-- url     : https://prove2.me/theorems/f31163d5-4254-4777-bc55-630c0121383c
-- title:
--   Multi Quad: sgn mul sgn
-- statement:
--   Blueprint K02: `ε_S ε_T = ε_{S ∆ T}`, since each `εⱼ² = 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L172-L186
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L172-L186

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.sgn_mul_sgn (ε : Fin m → ℤˣ) (S T : Finset (Fin m)) :
    sgn ε S * sgn ε T = sgn ε (S ∆ T) := by sorry
