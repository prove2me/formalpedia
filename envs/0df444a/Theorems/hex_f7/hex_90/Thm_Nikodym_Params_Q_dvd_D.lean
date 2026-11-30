-- Prove2me | Theorems.hex_f7.hex_90.Thm_Nikodym_Params_Q_dvd_D
-- name    : Nikodym.Params.Q_dvd_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:45.970222+00:00
-- url     : https://prove2.me/theorems/f790452d-7450-5078-9e51-816bd7b2e128
-- title:
--   Params: Q dvd D
-- statement:
--   Blueprint Q01: `Q j` divides `D i` for `1 ≤ j < i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L151-L152
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L151-L152

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.Q_dvd_D {j i : ℕ} (hj : 1 ≤ j) (hji : j < i) : Q n q j ∣ D n q i := by sorry
