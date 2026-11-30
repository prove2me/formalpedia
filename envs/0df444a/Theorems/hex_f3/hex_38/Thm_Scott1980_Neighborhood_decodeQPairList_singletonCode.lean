-- Prove2me | Theorems.hex_f3.hex_38.Thm_Scott1980_Neighborhood_decodeQPairList_singletonCode
-- name    : Scott1980.Neighborhood.decodeQPairList_singletonCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:53:55.828797+00:00
-- url     : https://prove2.me/theorems/f338ecac-37bf-5b0a-8522-720f91a2aa91
-- title:
--   Neighborhood: decode QPair List singleton Code
-- statement:
--   The Neighborhood construction uses the decode QPair List singleton Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L128-L132
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L128-L132

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.decodeQPairList_singletonCode (v : ℕ) :
    decodeQPairList (Nat.pair v 0 + 1) = [decodeRatPair v] := by sorry
