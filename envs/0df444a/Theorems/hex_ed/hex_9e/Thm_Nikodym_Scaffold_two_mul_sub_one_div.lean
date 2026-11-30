-- Prove2me | Theorems.hex_ed.hex_9e.Thm_Nikodym_Scaffold_two_mul_sub_one_div
-- name    : Nikodym.Scaffold.two_mul_sub_one_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:31.880072+00:00
-- url     : https://prove2.me/theorems/ed9e2818-6d93-4f17-89be-ab080244ea4a
-- title:
--   Scaffold: two mul sub one div
-- statement:
--   The exponent `2 * (h - 1) / n` of `Params.prod_D_sq_le` with `h = k + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L111-L114
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean#L111-L114

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
import Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
set_option autoImplicit true
open Finset Real
open Nikodym
open Nikodym.Scaffold

theorem Nikodym.Scaffold.two_mul_sub_one_div {n k : ℕ} :
    2 * (((k + 1 : ℕ) : ℝ) - 1) / (n : ℝ) = 2 * k / n := by sorry
