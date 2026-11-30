-- Prove2me | Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
-- name    : Nikodym.Params.ne_zero_of_one_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:29.809711+00:00
-- url     : https://prove2.me/theorems/f5e56c25-58eb-569f-8dfa-460ec5722da3
-- title:
--   Params: ne zero of one le
-- statement:
--   `1 ≤ n` is `n ≠ 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L46-L47
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L46-L47

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.ne_zero_of_one_le {m : ℕ} (hm : 1 ≤ m) : m ≠ 0 := by sorry
