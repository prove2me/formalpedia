-- Prove2me | Theorems.hex_eb.hex_c0.Thm_Scott1980_Neighborhood_Example12_neighborhoodSystem_eq_bot_of_le_elemZero_of_le_elemOne
-- name    : Scott1980.Neighborhood.Example12.neighborhoodSystem.eq_bot_of_le_elemZero_of_le_elemOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:34.511436+00:00
-- url     : https://prove2.me/theorems/ebc076e8-066b-5f43-895e-4be3eafddcd5
-- title:
--   neighborhood System: eq bot of le elem Zero of le elem One
-- statement:
--   **`⊥` is the unique common lower bound of `elemZero` and `elemOne`.** Any element approximated
--   by *both* total elements is exactly `⊥`: `element_classification` puts it at `bot`, `elemZero`, or
--   `elemOne`, and the latter two are excluded by incomparability. This is the order-theoretic
--   ingredient (continuity/flatness of `𝒯`) behind the uniqueness half of Exercise 2.16.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L320-L325
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example12.lean#L320-L325

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example12
open Scott1980.Neighborhood.Example12.neighborhoodSystem
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Example12.neighborhoodSystem.eq_bot_of_le_elemZero_of_le_elemOne {a : neighborhoodSystem.Element}
    (h0 : a ≤ elemZero) (h1 : a ≤ elemOne) : a = bot := by sorry
