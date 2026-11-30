-- Prove2me | Theorems.hex_ef.hex_b5.Thm_Scott1980_Neighborhood_Example44_consMap_strBot
-- name    : Scott1980.Neighborhood.Example44.consMap_strBot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:21.120143+00:00
-- url     : https://prove2.me/theorems/efb5aa08-2727-5066-b45f-1d5fb3aeaddb
-- title:
--   Example44: cons Map str Bot
-- statement:
--   `bx` on a partial element: `b(σ⊥) = (bσ)⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L157-L168
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example44.lean#L157-L168

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example44
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB

theorem Scott1980.Neighborhood.Example44.consMap_strBot (b : Bool) (σ : Str) :
    (consMap b).toElementMap (strBot σ) = strBot (b :: σ) := by sorry
