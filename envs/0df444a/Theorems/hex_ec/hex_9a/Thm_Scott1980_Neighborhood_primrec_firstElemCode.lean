-- Prove2me | Theorems.hex_ec.hex_9a.Thm_Scott1980_Neighborhood_primrec_firstElemCode
-- name    : Scott1980.Neighborhood.primrec_firstElemCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:40.241585+00:00
-- url     : https://prove2.me/theorems/ec9af9f3-e740-5120-8a25-7946aae64c66
-- title:
--   Neighborhood: primrec first Elem Code
-- statement:
--   The Neighborhood construction uses the primrec first Elem Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L187-L188
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L187-L188

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_firstElemCode : Nat.Primrec firstElemCode := by sorry
