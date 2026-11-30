-- Prove2me | Theorems.hex_fc.hex_d2.Thm_Nikodym_two_pow_ge_one
-- name    : Nikodym.two_pow_ge_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:00:33.014783+00:00
-- url     : https://prove2.me/theorems/fcd2878e-a11e-5fe9-b925-2ad8e87c7552
-- title:
--   Nikodym: two pow ge one
-- statement:
--   Blueprint M01: `(1 : ℝ) ≤ 2 ^ m`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L21-L22
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Arith.lean#L21-L22

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
set_option autoImplicit true
open Nikodym
open Real

theorem Nikodym.two_pow_ge_one (m : ℕ) : (1 : ℝ) ≤ 2 ^ m := by sorry
