-- Prove2me | Theorems.hex_ec.hex_28.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_mul_self
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:40:37.125704+00:00
-- url     : https://prove2.me/theorems/ec28e3b5-2c6d-556c-baea-e9fd33896523
-- title:
--   Exercise722: stream Arrow mul self
-- statement:
--   **Exercise 7.22l (Scott's first equation, unconditional).** `σ⃗·σ⃗ = σ⃗`, for the genuine
--   least-fixed-point `σ⃗`, with no side-condition.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L395-L397
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L395-L397

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_mul_self (σ : List Bool) :
    mulElem (streamArrow σ) (streamArrow σ) = streamArrow σ := by sorry
