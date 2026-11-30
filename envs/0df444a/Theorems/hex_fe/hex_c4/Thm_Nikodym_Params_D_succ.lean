-- Prove2me | Theorems.hex_fe.hex_c4.Thm_Nikodym_Params_D_succ
-- name    : Nikodym.Params.D_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:29:23.763231+00:00
-- url     : https://prove2.me/theorems/fec4c5b3-d661-54ca-82a9-0b5da325bd2e
-- title:
--   Params: D succ
-- statement:
--   Blueprint Q01: `D (i + 1) = D i * Q i` for `1 ≤ i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L137-L138
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L137-L138

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.D_succ {i : ℕ} (hi : 1 ≤ i) : D n q (i + 1) = D n q i * Q n q i := by sorry
