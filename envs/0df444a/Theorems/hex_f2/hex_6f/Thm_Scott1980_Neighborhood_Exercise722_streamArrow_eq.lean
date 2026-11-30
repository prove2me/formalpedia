-- Prove2me | Theorems.hex_f2.hex_6f.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_eq
-- name    : Scott1980.Neighborhood.Exercise722.streamArrow_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:24:33.811224+00:00
-- url     : https://prove2.me/theorems/f26fa7be-3573-51f4-ac85-155c2df9ff98
-- title:
--   Exercise722: stream Arrow eq
-- statement:
--   **`σ⃗ = σ·σ⃗`** (Scott's defining equation), unconditionally.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L333-L336
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L333-L336

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.streamArrow_eq (σ : List Bool) :
    mulElem (emb σ) (streamArrow σ) = streamArrow σ := by sorry
