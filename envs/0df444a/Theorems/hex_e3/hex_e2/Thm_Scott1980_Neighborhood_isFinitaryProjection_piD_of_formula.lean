-- Prove2me | Theorems.hex_e3.hex_e2.Thm_Scott1980_Neighborhood_isFinitaryProjection_piD_of_formula
-- name    : Scott1980.Neighborhood.isFinitaryProjection_piD_of_formula
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:02.920129+00:00
-- url     : https://prove2.me/theorems/e3e224a2-f0e5-5b8d-a351-5c6a4ae742a7
-- title:
--   Neighborhood: is Finitary Projection pi D of formula
-- statement:
--   **Exercise 8.27(b)(1).** If `piD d` satisfies Scott's step-closure formula (ii), it is a
--   finitary projection — a direct specialization of `Theorem85.lean`'s general
--   `isFinitaryProjection_of_formula`, no new proof needed beyond the specialization itself.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L456-L460
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L456-L460

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_piD_of_formula (d : ApproximableMap U U)
    (hii : ∀ (x : (funSpace U U).Element) {Y}, ((piD d).toElementMap x).mem Y ↔
      (funSpace U U).mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X) :
    IsFinitaryProjection (piD d) := by sorry
