-- Prove2me | Theorems.hex_f1.hex_5a.Thm_Scott1980_Neighborhood_decodeRatPair_clipLtCode
-- name    : Scott1980.Neighborhood.decodeRatPair_clipLtCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:20.377047+00:00
-- url     : https://prove2.me/theorems/f15a7391-9865-5f9b-9c1a-d24b5d1ba357
-- title:
--   Neighborhood: decode Rat Pair clip Lt Code
-- statement:
--   The Neighborhood construction uses the decode Rat Pair clip Lt Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L96-L99
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L96-L99

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.decodeRatPair_clipLtCode (m e : ℕ) :
    decodeRatPair (clipLtCode (Nat.pair m e)) = qpClipLt (decodeRat m) (decodeRatPair e) := by sorry
