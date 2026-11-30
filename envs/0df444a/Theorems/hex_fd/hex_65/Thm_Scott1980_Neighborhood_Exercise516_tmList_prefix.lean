-- Prove2me | Theorems.hex_fd.hex_65.Thm_Scott1980_Neighborhood_Exercise516_tmList_prefix
-- name    : Scott1980.Neighborhood.Exercise516.tmList_prefix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:17:29.859396+00:00
-- url     : https://prove2.me/theorems/fd65bf64-ae33-508c-83d9-063f6fdf2ea1
-- title:
--   Exercise516: tm List prefix
-- statement:
--   Thue–Morse prefixes are nested in the prefix order.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L177-L183
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L177-L183

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tmList_prefix {n m : ℕ} (h : n ≤ m) : tmList n <+: tmList m := by sorry
