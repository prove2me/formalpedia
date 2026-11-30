-- Prove2me | Theorems.hex_f4.hex_d2.Thm_Scott1980_Neighborhood_ht_tOpMap
-- name    : Scott1980.Neighborhood.ht_tOpMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:39.465845+00:00
-- url     : https://prove2.me/theorems/f4d203b3-b90c-55c2-9b67-1a58e5cf24e6
-- title:
--   Neighborhood: ht t Op Map
-- statement:
--   **`t` sends finitary projections to finitary projections** (Exercise 8.23's hypothesis `ht`),
--   via `tOp_tOpMap` and Proposition 8.10(b)'s `finitaryProjection_arrowComb`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L217-L221
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825FixedPoint.lean#L217-L221

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.ht_tOpMap (c : ApproximableMap U U) (hc : IsFinitaryProjection c) :
    ∀ a, IsFinitaryProjection a → IsFinitaryProjection (Exercise823.tOp (tOpMap c) a) := by sorry
