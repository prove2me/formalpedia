-- Prove2me | Theorems.hex_e5.hex_8d.Thm_Scott1980_Neighborhood_Exercise811_isRetraction_a
-- name    : Scott1980.Neighborhood.Exercise811.isRetraction_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:51.75624+00:00
-- url     : https://prove2.me/theorems/e58ddef8-7198-5d7b-bedb-7c731379881e
-- title:
--   Exercise811: is Retraction a
-- statement:
--   **Exercise 8.11 (second part, retraction).** `a ∘ a = a`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L165-L189
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise811.lean#L165-L189

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise811.isRetraction_a : IsRetraction a := by sorry
