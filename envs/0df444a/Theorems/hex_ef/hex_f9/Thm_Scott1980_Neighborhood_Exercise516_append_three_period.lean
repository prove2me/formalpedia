-- Prove2me | Theorems.hex_ef.hex_f9.Thm_Scott1980_Neighborhood_Exercise516_append_three_period
-- name    : Scott1980.Neighborhood.Exercise516.append_three_period
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:27:59.344284+00:00
-- url     : https://prove2.me/theorems/eff9fc83-e2b9-45f1-ab8c-011fbe048181
-- title:
--   Exercise516: append three period
-- statement:
--   Positions differing by `|a|` inside `a ++ (a ++ a)` carry the same symbol, for indices `< 2|a|`
--   (the three copies of `a` are identical).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L189-L199
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean#L189-L199

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
import Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
open Example44 ExampleB NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise516.append_three_period {α : Type*} (a : List α) (m : ℕ) (hm : m < 2 * a.length) :
    (a ++ (a ++ a))[m]? = (a ++ (a ++ a))[m + a.length]? := by sorry
