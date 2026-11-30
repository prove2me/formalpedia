-- Prove2me | Theorems.hex_fc.hex_51.Thm_Nikodym_LowerBound_mul_le
-- name    : Nikodym.LowerBound.mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:41:03.179622+00:00
-- url     : https://prove2.me/theorems/fc513cc0-658d-4a21-8f87-5e7eae818332
-- title:
--   Lower Bound: mul le
-- statement:
--   Blueprint C05: `r * L ≤ a * M + L` for `r = a * M / L + 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L27-L30
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Arithmetic/Multiplicity.lean#L27-L30

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity
set_option autoImplicit true
open Nikodym Nikodym.LowerBound

theorem Nikodym.LowerBound.mul_le (a M L : ℕ) :
    (a * M / L + 1) * L ≤ a * M + L := by sorry
