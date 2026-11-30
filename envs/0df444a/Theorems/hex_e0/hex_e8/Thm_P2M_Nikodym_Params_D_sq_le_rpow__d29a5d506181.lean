-- Prove2me | Theorems.hex_e0.hex_e8.Thm_P2M_Nikodym_Params_D_sq_le_rpow__d29a5d506181
-- name    : P2M_Nikodym_Params_D_sq_le_rpow__d29a5d506181
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:32.384165+00:00
-- url     : https://prove2.me/theorems/e0e883b0-26ac-4328-ab71-61f2a7775fc6
-- title:
--   P2 M Nikodym Params D sq le rpow  d29a5d506181: P2 M Nikodym Params D sq le rpow  d29a5d506181
-- statement:
--   Blueprint Q01: the crude bound `(D (i+1) : ℝ) ^ 2 ≤ q^{2/n}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L289-L297
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L289-L297

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem P2M_Nikodym_Params_D_sq_le_rpow__d29a5d506181 (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 / (n : ℝ)) := by sorry

alias «Nikodym».«Params».«D_sq_le_rpow'» := P2M_Nikodym_Params_D_sq_le_rpow__d29a5d506181
