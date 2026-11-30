-- Prove2me | Theorems.hex_f4.hex_17.Thm_Scott1980_Neighborhood_presentedIntervals_decodeQPairList_clipGeListCode
-- name    : Scott1980.Neighborhood.presentedIntervals_decodeQPairList_clipGeListCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:58:05.772877+00:00
-- url     : https://prove2.me/theorems/f4171840-4550-5fd0-9bbc-2a517b9910a4
-- title:
--   Neighborhood: presented Intervals decode QPair List clip Ge List Code
-- statement:
--   The Neighborhood construction uses the presented Intervals decode QPair List clip Ge List Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L171-L178
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L171-L178

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.presentedIntervals_decodeQPairList_clipGeListCode (m c : ℕ) :
    presentedIntervals (decodeQPairList (clipGeListCode m c)) =
      presentedIntervals (decodeQPairList c) ∩ Set.Ici (decodeRat m) := by sorry
