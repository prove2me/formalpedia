-- Prove2me | Theorems.hex_e1.hex_fb.Thm_Scott1980_Neighborhood_isPeriodicMask_eq_one_iff
-- name    : Scott1980.Neighborhood.isPeriodicMask_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:09.361748+00:00
-- url     : https://prove2.me/theorems/e1fb9f13-0b18-5f35-955f-6986d2ca32d0
-- title:
--   Neighborhood: is Periodic Mask eq one iff
-- statement:
--   The Neighborhood construction uses the is Periodic Mask eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L94-L98
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L94-L98

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.isPeriodicMask_eq_one_iff (k j m : ℕ) :
    isPeriodicMask k j m = 1 ↔ myUpsample j k (myModPow2 m (2 ^ j)) = myModPow2 m (2 ^ k) := by sorry
