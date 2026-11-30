-- Prove2me | Theorems.hex_f9.hex_12.Thm_Scott1980_Neighborhood_primrec_clipGeCode
-- name    : Scott1980.Neighborhood.primrec_clipGeCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:26.191467+00:00
-- url     : https://prove2.me/theorems/f9124858-b873-4b82-9410-847f7613378b
-- title:
--   Neighborhood: primrec clip Ge Code
-- statement:
--   The Neighborhood construction uses the primrec clip Ge Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L87-L94
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L87-L94

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_clipGeCode : Nat.Primrec clipGeCode := by sorry
