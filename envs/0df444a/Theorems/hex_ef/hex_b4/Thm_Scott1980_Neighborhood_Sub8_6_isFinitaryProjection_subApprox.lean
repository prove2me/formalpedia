-- Prove2me | Theorems.hex_ef.hex_b4.Thm_Scott1980_Neighborhood_Sub8_6_isFinitaryProjection_subApprox
-- name    : Scott1980.Neighborhood.Sub8_6.isFinitaryProjection_subApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:02.442456+00:00
-- url     : https://prove2.me/theorems/efb4df00-ce05-562c-b0f0-469da6e483a5
-- title:
--   Sub8 6: is Finitary Projection sub Approx
-- statement:
--   **Theorem 8.6(b), in full.** `subApprox` is a finitary projection on `(E → E)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L425-L426
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L425-L426

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6

theorem Scott1980.Neighborhood.Sub8_6.isFinitaryProjection_subApprox : IsFinitaryProjection (subApprox (E := E)) := by sorry
