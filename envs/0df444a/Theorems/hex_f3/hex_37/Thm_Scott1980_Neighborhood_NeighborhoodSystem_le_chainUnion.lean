-- Prove2me | Theorems.hex_f3.hex_37.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_chainUnion
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.le_chainUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:54:06.27689+00:00
-- url     : https://prove2.me/theorems/f337657b-93cc-5ead-a08b-6fea7268e5e5
-- title:
--   Neighborhood System: le chain Union
-- statement:
--   Every member of the chain approximates the union `⋃ C`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise124.lean#L58-L60
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise124.lean#L58-L60

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic
import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.le_chainUnion (C : Set V.Element) (hne : C.Nonempty) (hchain : IsChain (· ≤ ·) C)
    {x : V.Element} (hx : x ∈ C) : x ≤ V.chainUnion C hne hchain := by sorry
