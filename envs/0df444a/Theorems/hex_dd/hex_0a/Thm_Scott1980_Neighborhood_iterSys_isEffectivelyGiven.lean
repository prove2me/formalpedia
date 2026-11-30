-- Prove2me | Theorems.hex_dd.hex_0a.Thm_Scott1980_Neighborhood_iterSys_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.iterSys_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:38.554049+00:00
-- url     : https://prove2.me/theorems/dd0a014d-8718-5aac-a9dc-0387ba8d988a
-- title:
--   Neighborhood: iter Sys is Effectively Given
-- statement:
--   **Exercise 7.15 (Scott 1981, PRG-19) — the infinite iterate `D^∞` is effectively given.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1742-L1745
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise715.lean#L1742-L1745

import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Exercise510
open Domain.Recursive
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)
variable {P}

theorem Scott1980.Neighborhood.iterSys_isEffectivelyGiven (e : V.IsEffectivelyGiven) :
    (iterSys V).IsEffectivelyGiven := by sorry
