-- Prove2me | Theorems.hex_fe.hex_85.Thm_Scott1980_Neighborhood_Subsystem_retraction_of_subsystem
-- name    : Scott1980.Neighborhood.Subsystem.retraction_of_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:24.192869+00:00
-- url     : https://prove2.me/theorems/fe856d7d-d768-5a4f-98e4-17f550978a36
-- title:
--   Subsystem: retraction of subsystem
-- statement:
--   **Proposition 8.2 (Scott 1981, PRG-19), packaged.** `D ◁ E` induces a retraction `a` on `E`
--   whose fixed-point set is (order-isomorphic to) `|D|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition82.lean#L114-L117
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition82.lean#L114-L117

import Definitions.hex_74.hex_79.Def_Scott1980_Neighborhood_Definition81
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.Subsystem.retraction_of_subsystem (h : D ◁ E) :
    IsRetraction (retractionOfSubsystem h) ∧
      Nonempty (D.Element ≃o {y : E.Element // (retractionOfSubsystem h).toElementMap y = y}) := by sorry
