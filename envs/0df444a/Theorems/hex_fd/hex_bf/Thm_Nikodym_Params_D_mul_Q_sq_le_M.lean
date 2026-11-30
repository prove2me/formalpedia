-- Prove2me | Theorems.hex_fd.hex_bf.Thm_Nikodym_Params_D_mul_Q_sq_le_M
-- name    : Nikodym.Params.D_mul_Q_sq_le_M
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:04.749232+00:00
-- url     : https://prove2.me/theorems/fdbf26ad-e8b3-5e7b-9945-a843afb77871
-- title:
--   Params: D mul Q sq le M
-- statement:
--   Blueprint Q01: `D i * Q i ^ 2 ≤ M`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L233-L235
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L233-L235

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_mul_Q_sq_le_M (hn : 1 ≤ n) (hq : 1 ≤ q) {i : ℕ} (hi : 1 ≤ i) :
    D n q i * Q n q i ^ 2 ≤ M n q := by sorry
