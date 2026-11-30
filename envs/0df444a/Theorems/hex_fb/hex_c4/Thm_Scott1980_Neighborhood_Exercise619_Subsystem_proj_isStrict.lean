-- Prove2me | Theorems.hex_fb.hex_c4.Thm_Scott1980_Neighborhood_Exercise619_Subsystem_proj_isStrict
-- name    : Scott1980.Neighborhood.Exercise619.Subsystem.proj_isStrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:40.010801+00:00
-- url     : https://prove2.me/theorems/fbc433db-4f55-5091-ba9e-f641b23ec4b5
-- title:
--   Subsystem: proj is Strict
-- statement:
--   The projection `j : E → D` of a subsystem is **strict**.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L542-L547
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L542-L547

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.Subsystem.proj_isStrict {α : Type*} {D E : NeighborhoodSystem α} (h : D ◁ E) :
    IsStrict h.proj := by sorry
