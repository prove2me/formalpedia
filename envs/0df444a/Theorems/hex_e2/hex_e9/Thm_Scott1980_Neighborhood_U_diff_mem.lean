-- Prove2me | Theorems.hex_e2.hex_e9.Thm_Scott1980_Neighborhood_U_diff_mem
-- name    : Scott1980.Neighborhood.U_diff_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:20:01.466012+00:00
-- url     : https://prove2.me/theorems/e2e91ce8-ff34-501f-b048-2b9909068397
-- title:
--   Neighborhood: U diff mem
-- statement:
--   **`U` is closed under set-difference of two of its own neighbourhoods** (or the difference is
--   empty): `IntervalPrimrec.lean`'s `diffLists`/`presentedIntervals_diffLists`, built unconditionally
--   from `Ico_diff_Ico`, already witnesses presentability of the raw difference; only non-emptiness can
--   fail.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L85-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L85-L91

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.U_diff_mem {X Y : Set ℚ} (hX : U.mem X) (hY : U.mem Y) : X \ Y = ∅ ∨ U.mem (X \ Y) := by sorry
