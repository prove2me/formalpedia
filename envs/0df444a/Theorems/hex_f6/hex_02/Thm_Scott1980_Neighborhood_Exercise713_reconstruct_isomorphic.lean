-- Prove2me | Theorems.hex_f6.hex_02.Thm_Scott1980_Neighborhood_Exercise713_reconstruct_isomorphic
-- name    : Scott1980.Neighborhood.Exercise713.reconstruct_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:06:40.891025+00:00
-- url     : https://prove2.me/theorems/f6028e86-2ce5-5fc2-ba93-f7e258453312
-- title:
--   Exercise713: reconstruct isomorphic
-- statement:
--   **Exercise 7.13 (⇒, "essentially any effectively given system").** The system reconstructed from
--   an effectively given `V` via its `INCL` relation is domain-isomorphic to `V`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L406-L407
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise713.lean#L406-L407

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise713.reconstruct_isomorphic (P : ComputablePresentation V) : reconstruct P ≅ᴰ V := by sorry
