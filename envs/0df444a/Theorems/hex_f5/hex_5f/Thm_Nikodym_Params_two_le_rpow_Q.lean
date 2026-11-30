-- Prove2me | Theorems.hex_f5.hex_5f.Thm_Nikodym_Params_two_le_rpow_Q
-- name    : Nikodym.Params.two_le_rpow_Q
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:57:01.956883+00:00
-- url     : https://prove2.me/theorems/f55fc34d-7a03-5057-9315-3512a719b997
-- title:
--   Params: two le rpow Q
-- statement:
--   Blueprint Q02: `2 ≤ q^{1/(n 2^i)}` for `1 ≤ i ≤ h-1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L332-L351
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L332-L351

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.two_le_rpow_Q {h i : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) (hi : 1 ≤ i) (hih : i ≤ h - 1) :
    (2 : ℝ) ≤ (q : ℝ) ^ (1 / ((n : ℝ) * 2 ^ i)) := by sorry
