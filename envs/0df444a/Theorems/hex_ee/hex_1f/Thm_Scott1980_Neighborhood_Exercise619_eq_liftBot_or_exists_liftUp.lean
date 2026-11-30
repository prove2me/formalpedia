-- Prove2me | Theorems.hex_ee.hex_1f.Thm_Scott1980_Neighborhood_Exercise619_eq_liftBot_or_exists_liftUp
-- name    : Scott1980.Neighborhood.Exercise619.eq_liftBot_or_exists_liftUp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:08.575641+00:00
-- url     : https://prove2.me/theorems/ee1f427d-5b44-594e-ad78-317a9190d1ee
-- title:
--   Exercise619: eq lift Bot or exists lift Up
-- statement:
--   **Exercise 6.26 — "describe in terms of elements".** Every element of `𝒟_⊥` is either the fresh
--   bottom or a lifted `𝒟`-element: `|𝒟_⊥| ≅ |𝒟|_⊥`. (`Prop`-level; the case split on "does `z` contain
--   `0Δ`?" uses excluded middle — the only non-constructive step in this module.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L209-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise626.lean#L209-L222

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_e3.hex_10.Def_Scott1980_Neighborhood_Exercise626
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D : NeighborhoodSystem Str}
variable {hD : ∀ X, D.mem X → X.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.eq_liftBot_or_exists_liftUp (z : (liftTok D hD).Element) :
    z = liftBot D hD ∨ ∃ x : D.Element, z = liftUp (hD := hD) x := by sorry
