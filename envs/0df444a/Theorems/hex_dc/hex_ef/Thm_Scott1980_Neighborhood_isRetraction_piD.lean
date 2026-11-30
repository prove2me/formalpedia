-- Prove2me | Theorems.hex_dc.hex_ef.Thm_Scott1980_Neighborhood_isRetraction_piD
-- name    : Scott1980.Neighborhood.isRetraction_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:03.044653+00:00
-- url     : https://prove2.me/theorems/dcef6fcf-0cda-47e8-bed8-de24559e320c
-- title:
--   Neighborhood: is Retraction pi D
-- statement:
--   **`Π(d)` is a retraction, for any `d`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L320-L333
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L320-L333

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isRetraction_piD (d : ApproximableMap U U) : IsRetraction (piD d) := by sorry
