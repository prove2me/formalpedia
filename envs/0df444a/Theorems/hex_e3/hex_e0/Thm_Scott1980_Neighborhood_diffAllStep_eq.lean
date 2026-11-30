-- Prove2me | Theorems.hex_e3.hex_e0.Thm_Scott1980_Neighborhood_diffAllStep_eq
-- name    : Scott1980.Neighborhood.diffAllStep_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:13.352335+00:00
-- url     : https://prove2.me/theorems/e3e0c7dd-2ce8-5f28-b41f-70a57c8e5365
-- title:
--   Neighborhood: diff All Step eq
-- statement:
--   The Neighborhood construction uses the diff All Step eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L313-L314
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L313-L314

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.diffAllStep_eq (acc x : ℕ) : diffAllStep (Nat.pair x (Nat.pair acc 0)) = diffSingleCode acc x := by sorry
