-- Prove2me | Theorems.hex_f9.hex_57.Thm_Scott1980_Neighborhood_Subsystem_ProjectionPair_mem_lowerSet
-- name    : Scott1980.Neighborhood.Subsystem.ProjectionPair.mem_lowerSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:14:08.35638+00:00
-- url     : https://prove2.me/theorems/f957b3fe-81bb-5a30-b6a1-df0b468badbd
-- title:
--   Projection Pair: mem lower Set
-- statement:
--   The Projection Pair construction uses the mem lower Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L92-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise625.lean#L92-L93

import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_51.hex_ea.Def_Scott1980_Neighborhood_Exercise625
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
variable {α : Type*} {D E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Subsystem Scott1980.Neighborhood.Subsystem.ProjectionPair

theorem Scott1980.Neighborhood.Subsystem.ProjectionPair.mem_lowerSet (P : ProjectionPair D E) {y : E.Element} {x : D.Element} :
    x ∈ P.lowerSet y ↔ P.inj.toElementMap x ≤ y := by sorry
