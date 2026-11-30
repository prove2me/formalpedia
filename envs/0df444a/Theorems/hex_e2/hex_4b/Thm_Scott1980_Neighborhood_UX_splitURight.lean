-- Prove2me | Theorems.hex_e2.hex_4b.Thm_Scott1980_Neighborhood_UX_splitURight
-- name    : Scott1980.Neighborhood.UX_splitURight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:52:44.049557+00:00
-- url     : https://prove2.me/theorems/e24b2525-8645-5a0f-a4cd-3e17dec06884
-- title:
--   Neighborhood: UX split URight
-- statement:
--   The Neighborhood construction uses the UX split URight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L265-L280
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L265-L280

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.UX_splitURight (n : ℕ) :
    UX (splitURight n) = UX n ∩ Set.Ici (decodeRat (splitMidCode n)) := by sorry
