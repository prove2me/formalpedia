-- Prove2me | Theorems.hex_fb.hex_b7.Thm_Scott1980_Neighborhood_Exercise514_Fun_isApprox
-- name    : Scott1980.Neighborhood.Exercise514.Fun_isApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:59:18.285666+00:00
-- url     : https://prove2.me/theorems/fbb7d066-d2d8-5797-861a-b227cce1073c
-- title:
--   Exercise514: Fun is Approx
-- statement:
--   Every `Fun u` is itself approximable, so `fun` really lands in the continuous maps.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L184-L191
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L184-L191

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.Fun_isApprox (u : Set ℕ) : IsApprox (Fun u) := by sorry
