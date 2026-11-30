-- Prove2me | Theorems.hex_e9.hex_b7.Thm_Scott1980_Neighborhood_primrec_splitURight
-- name    : Scott1980.Neighborhood.primrec_splitURight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:51.186128+00:00
-- url     : https://prove2.me/theorems/e9b70c28-6df9-589a-a82b-f06ab224ae01
-- title:
--   Neighborhood: primrec split URight
-- statement:
--   The Neighborhood construction uses the primrec split URight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L218-L220
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L218-L220

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_splitURight : Nat.Primrec splitURight := by sorry
