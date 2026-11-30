-- Prove2me | Theorems.hex_e4.hex_81.Thm_Scott1980_Neighborhood_Subsystem_isProjection_retractionOfSubsystem
-- name    : Scott1980.Neighborhood.Subsystem.isProjection_retractionOfSubsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:28:23.177983+00:00
-- url     : https://prove2.me/theorems/e481330d-4d20-5425-96f2-f7e4593851ba
-- title:
--   Subsystem: is Projection retraction Of Subsystem
-- statement:
--   **Every `retractionOfSubsystem h` is a projection** (Definition 8.3).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L64-L66
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean#L64-L66

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem
variable {h : D ◁ E}

theorem Scott1980.Neighborhood.Subsystem.isProjection_retractionOfSubsystem (h : D ◁ E) :
    IsProjection (retractionOfSubsystem h) := by sorry
