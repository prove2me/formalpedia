-- Prove2me | Theorems.hex_ff.hex_43.Thm_Scott1980_Neighborhood_Exercise516_tmList_zero
-- name    : Scott1980.Neighborhood.Exercise516.tmList_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:33:16.975458+00:00
-- url     : https://prove2.me/theorems/ff4387ca-ac5d-5735-a327-ec9264e5eb9e
-- title:
--   Exercise516: tm List zero
-- statement:
--   The Exercise516 construction uses the tm List zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L168-L168
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L168-L168

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tmList_zero : tmList 0 = [] := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise516.tmList_zero
