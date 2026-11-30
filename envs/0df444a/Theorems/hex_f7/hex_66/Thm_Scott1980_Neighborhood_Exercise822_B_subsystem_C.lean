-- Prove2me | Theorems.hex_f7.hex_66.Thm_Scott1980_Neighborhood_Exercise822_B_subsystem_C
-- name    : Scott1980.Neighborhood.Exercise822.B_subsystem_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:05:46.87482+00:00
-- url     : https://prove2.me/theorems/f76654bf-512f-5793-b62d-d0f9f3bd0ebb
-- title:
--   Exercise822: B subsystem C
-- statement:
--   **`B` is a literal subsystem of `C`** (Definition 6.10): every `B`-neighbourhood is already a
--   `C`-neighbourhood, and consistency is inherited — if two cones intersect to a `C`-neighbourhood
--   (hence nonempty), `cone_trichotomy` rules out the disjoint case, so the intersection is already the
--   smaller of the two cones.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise822.lean#L102-L110
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise822.lean#L102-L110

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_3a.hex_f7.Def_Scott1980_Neighborhood_Exercise822
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB Example44 Example62
open Scott1980.Neighborhood.Exercise822

theorem Scott1980.Neighborhood.Exercise822.B_subsystem_C : B ◁ C := by sorry
