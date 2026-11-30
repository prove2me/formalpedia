-- Prove2me | Theorems.hex_ea.hex_76.Thm_Scott1980_Neighborhood_ApproximableMap_inclMap_bot
-- name    : Scott1980.Neighborhood.ApproximableMap.inclMap_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:54:56.639472+00:00
-- url     : https://prove2.me/theorems/ea76808f-67c6-5d2b-a28f-873f1ee3e2b3
-- title:
--   Approximable Map: incl Map bot
-- statement:
--   The inclusion is strict: `ι(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L110-L121
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L110-L121

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.inclMap_bot (a : V.Element) : (inclMap a).toElementMap (relSystem a).bot = V.bot := by sorry
