-- Prove2me | Theorems.hex_f4.hex_34.Thm_Scott1980_Neighborhood_presentedIntervals_diffSingleList
-- name    : Scott1980.Neighborhood.presentedIntervals_diffSingleList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:11.910145+00:00
-- url     : https://prove2.me/theorems/f4346079-5028-5b13-a612-59903c93164e
-- title:
--   Neighborhood: presented Intervals diff Single List
-- statement:
--   The Neighborhood construction uses the presented Intervals diff Single List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L181-L188
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L181-L188

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.presentedIntervals_diffSingleList (L : List (ℚ × ℚ)) (q : ℚ × ℚ) :
    presentedIntervals (diffSingleList L q) = presentedIntervals L \ Set.Ico q.1 q.2 := by sorry
