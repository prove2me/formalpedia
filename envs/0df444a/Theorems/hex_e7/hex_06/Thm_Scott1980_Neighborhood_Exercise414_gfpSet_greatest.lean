-- Prove2me | Theorems.hex_e7.hex_06.Thm_Scott1980_Neighborhood_Exercise414_gfpSet_greatest
-- name    : Scott1980.Neighborhood.Exercise414.gfpSet_greatest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:35.360876+00:00
-- url     : https://prove2.me/theorems/e706dae6-9728-446e-83a4-535b4000ef19
-- title:
--   Exercise414: gfp Set greatest
-- statement:
--   **Exercise 4.14 (Scott 1981, PRG-19).** `gfpSet f` is the *greatest* fixed point: any fixed
--   point `y = f(y)` satisfies `y ⊆ g`. Hence `f` *does* have a maximum fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L64-L65
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise414.lean#L64-L65

import Mathlib.Data.Set.Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise414
variable {A : Type*}

theorem Scott1980.Neighborhood.Exercise414.gfpSet_greatest (f : Set A → Set A) {y : Set A} (hy : f y = y) :
    y ⊆ gfpSet f := by sorry
