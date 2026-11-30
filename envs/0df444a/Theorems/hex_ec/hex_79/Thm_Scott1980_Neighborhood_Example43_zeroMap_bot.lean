-- Prove2me | Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
-- name    : Scott1980.Neighborhood.Example43.zeroMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:06:28.760139+00:00
-- url     : https://prove2.me/theorems/ec793861-1430-5cf5-a93f-ac0f92c9267b
-- title:
--   Example43: zero Map bot
-- statement:
--   `zero(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L261-L262
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example43.lean#L261-L262

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example43
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Example43.zeroMap_bot : zeroMap.toElementMap N.bot = T.bot := by sorry
