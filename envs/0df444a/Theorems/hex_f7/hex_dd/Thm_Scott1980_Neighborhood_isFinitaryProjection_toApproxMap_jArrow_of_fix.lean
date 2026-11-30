-- Prove2me | Theorems.hex_f7.hex_dd.Thm_Scott1980_Neighborhood_isFinitaryProjection_toApproxMap_jArrow_of_fix
-- name    : Scott1980.Neighborhood.isFinitaryProjection_toApproxMap_jArrow_of_fix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:37.490137+00:00
-- url     : https://prove2.me/theorems/f7dda7da-a21d-47e2-a358-deb071dd816e
-- title:
--   Neighborhood: is Finitary Projection to Approx Map j Arrow of fix
-- statement:
--   **Any `j_→`-decoded fixed point of `subU` is a finitary projection of `𝒰`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L234-L240
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L234-L240

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_toApproxMap_jArrow_of_fix {w : U.Element}
    (hw : subU.toElementMap w = w) :
    IsFinitaryProjection (toApproxMap (jArrow.toElementMap w)) := by sorry
