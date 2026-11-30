-- Prove2me | Theorems.hex_e6.hex_b2.Thm_P2M_Nikodym_Params_D_pow_le__75d9f20374df
-- name    : P2M_Nikodym_Params_D_pow_le__75d9f20374df
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:30:03.508004+00:00
-- url     : https://prove2.me/theorems/e6b2af83-b2e3-5fa2-a106-601febd37694
-- title:
--   P2 M Nikodym Params D pow le  75d9f20374df: P2 M Nikodym Params D pow le  75d9f20374df
-- statement:
--   Blueprint Q01: `(D i) ^ n ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L223-L230
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L223-L230

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem P2M_Nikodym_Params_D_pow_le__75d9f20374df (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) : D n q i ^ n ≤ q := by sorry

alias «Nikodym».«Params».«D_pow_le'» := P2M_Nikodym_Params_D_pow_le__75d9f20374df
