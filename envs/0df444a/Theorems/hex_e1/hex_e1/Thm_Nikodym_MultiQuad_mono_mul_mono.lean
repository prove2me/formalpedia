-- Prove2me | Theorems.hex_e1.hex_e1.Thm_Nikodym_MultiQuad_mono_mul_mono
-- name    : Nikodym.MultiQuad.mono_mul_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:01:28.060443+00:00
-- url     : https://prove2.me/theorems/e1e15372-a2a6-402f-abcb-dbf503321dbf
-- title:
--   Multi Quad: mono mul mono
-- statement:
--   Blueprint K02: product of monomials, with squares reduced via `gen_sq`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L137-L153
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Order.lean#L137-L153

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}

theorem Nikodym.MultiQuad.mono_mul_mono (r : Fin m → ℕ) (S T : Finset (Fin m)) :
    mono r S * mono r T =
      (∏ j ∈ S ∩ T, (r j : Order r)) * mono r (S ∆ T) := by sorry
