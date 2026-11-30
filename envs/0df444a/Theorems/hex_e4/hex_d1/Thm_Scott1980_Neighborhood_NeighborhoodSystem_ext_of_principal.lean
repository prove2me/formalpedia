-- Prove2me | Theorems.hex_e4.hex_d1.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext_of_principal
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.ext_of_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:52.041162+00:00
-- url     : https://prove2.me/theorems/e4d1fbb8-2b3c-5bfd-8b29-442001f5cd33
-- title:
--   Neighborhood System: ext of principal
-- statement:
--   Choice-free extensionality from agreement on principal inputs (cf. Exercise 6.27).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L90-L102
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L90-L102

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.ext_of_principal {β : Type*} {W : NeighborhoodSystem β}
    {f g : ApproximableMap V W}
    (h : ∀ (X : Set α) (hX : V.mem X),
      f.toElementMap (V.principal hX) = g.toElementMap (V.principal hX)) : f = g := by sorry
