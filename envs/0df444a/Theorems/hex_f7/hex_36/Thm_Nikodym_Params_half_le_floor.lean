-- Prove2me | Theorems.hex_f7.hex_36.Thm_Nikodym_Params_half_le_floor
-- name    : Nikodym.Params.half_le_floor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:52:50.968366+00:00
-- url     : https://prove2.me/theorems/f73686de-5c7d-53d1-ac43-ce4ad1b1ffe4
-- title:
--   Params: half le floor
-- statement:
--   If `y ≥ 2` then `y / 2 ≤ ⌊y⌋₊`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L103-L109
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Parameters.lean#L103-L109

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}

theorem Nikodym.Params.half_le_floor {y : ℝ} (hy : 2 ≤ y) : y / 2 ≤ ⌊y⌋₊ := by sorry
