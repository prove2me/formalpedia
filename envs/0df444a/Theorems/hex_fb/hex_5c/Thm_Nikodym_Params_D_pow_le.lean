-- Prove2me | Theorems.hex_fb.hex_5c.Thm_Nikodym_Params_D_pow_le
-- name    : Nikodym.Params.D_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:16.019046+00:00
-- url     : https://prove2.me/theorems/fb5c8688-4c14-4f9f-9b6a-11074fe9dbb0
-- title:
--   Params: D pow le
-- statement:
--   Blueprint Q01: `(D i) ^ (n * 2^{i-1}) ≤ q^{2^{i-1} - 1}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L200-L220
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L200-L220

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_pow_le (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    D n q i ^ (n * 2 ^ (i - 1)) ≤ q ^ (2 ^ (i - 1) - 1) := by sorry
