-- Prove2me | Theorems.hex_fd.hex_74.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_subset_iff
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_subset_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:43.794355+00:00
-- url     : https://prove2.me/theorems/fd74b0b2-f956-538f-92b6-6571d4c4b8ff
-- title:
--   Neighborhood: presented Intervals decode QPair List subset iff
-- statement:
--   **Subset between `presentedIntervals`-coded sets reduces to non-emptiness of `diffCode`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L447-L450
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L447-L450

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_subset_iff (c1 c2 : ℕ) :
    presentedIntervals (decodeQPairList c1) ⊆ presentedIntervals (decodeQPairList c2) ↔
      ¬ (presentedIntervals (decodeQPairList (diffCode c1 c2))).Nonempty := by sorry
