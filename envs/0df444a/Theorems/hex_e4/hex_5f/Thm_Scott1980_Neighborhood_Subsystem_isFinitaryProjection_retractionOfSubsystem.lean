-- Prove2me | Theorems.hex_e4.hex_5f.Thm_Scott1980_Neighborhood_Subsystem_isFinitaryProjection_retractionOfSubsystem
-- name    : Scott1980.Neighborhood.Subsystem.isFinitaryProjection_retractionOfSubsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:58.893099+00:00
-- url     : https://prove2.me/theorems/e45f60a5-fde4-4e26-b983-b689f87d6a0b
-- title:
--   Subsystem: is Finitary Projection retraction Of Subsystem
-- statement:
--   **Every `retractionOfSubsystem h` is a finitary projection** (Definition 8.3, both clauses).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L75-L77
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L75-L77

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}

theorem Scott1980.Neighborhood.Subsystem.isFinitaryProjection_retractionOfSubsystem (h : D ◁ E) :
    IsFinitaryProjection (retractionOfSubsystem h) := by sorry
