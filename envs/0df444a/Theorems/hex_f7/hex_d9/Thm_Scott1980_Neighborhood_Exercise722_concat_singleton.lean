-- Prove2me | Theorems.hex_f7.hex_d9.Thm_Scott1980_Neighborhood_Exercise722_concat_singleton
-- name    : Scott1980.Neighborhood.Exercise722.concat_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:44:55.341192+00:00
-- url     : https://prove2.me/theorems/f7d90629-342c-5f2d-8c92-2c6cf95e4f33
-- title:
--   Exercise722: concat singleton
-- statement:
--   `{a}{b} = {a ++ b}`: concatenation of singletons is the singleton of the concatenation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L121-L126
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722.lean#L121-L126

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.Exercise722.concat_singleton (a b : List Bool) : concat {a} {b} = {a ++ b} := by sorry
