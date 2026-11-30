-- Prove2me | Theorems.hex_e4.hex_64.Thm_P2M_Scott1980_Neighborhood_toElementMap_piDApply__d8e2519f2be3
-- name    : P2M_Scott1980_Neighborhood_toElementMap_piDApply__d8e2519f2be3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:29.170802+00:00
-- url     : https://prove2.me/theorems/e464da31-413f-5da8-bb55-fe256639e9f7
-- title:
--   P2 M Scott1980 Neighborhood to Element Map pi DApply  d8e2519f2be3: P2 M Scott1980 Neighborhood to Element Map pi DApply  d8e2519f2be3
-- statement:
--   `piDApply`'s defining formula, restated via `piDType`/`piDTypeMap`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L683-L686
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L683-L686

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem P2M_Scott1980_Neighborhood_toElementMap_piDApply__d8e2519f2be3 (d f : ApproximableMap U U) (t : U.Element) :
    (piDApply d f).toElementMap t =
      (piDType d (subU.toElementMap t)).toElementMap (f.toElementMap (subU.toElementMap t)) := by sorry

alias «Scott1980».«Neighborhood».«toElementMap_piDApply'» := P2M_Scott1980_Neighborhood_toElementMap_piDApply__d8e2519f2be3
