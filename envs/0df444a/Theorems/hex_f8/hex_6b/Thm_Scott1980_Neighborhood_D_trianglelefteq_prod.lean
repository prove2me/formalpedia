-- Prove2me | Theorems.hex_f8.hex_6b.Thm_Scott1980_Neighborhood_D_trianglelefteq_prod
-- name    : Scott1980.Neighborhood.D_trianglelefteq_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:44:05.066853+00:00
-- url     : https://prove2.me/theorems/f86ba239-e34e-4a34-938f-6916f22ef986
-- title:
--   Neighborhood: D trianglelefteq prod
-- statement:
--   **Exercise 8.20, `D ⊴ D×D`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L199-L199
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L199-L199

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} (D : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.D_trianglelefteq_prod : D ⊴ prod D D := by sorry
