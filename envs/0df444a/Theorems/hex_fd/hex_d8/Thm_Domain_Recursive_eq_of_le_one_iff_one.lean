-- Prove2me | Theorems.hex_fd.hex_d8.Thm_Domain_Recursive_eq_of_le_one_iff_one
-- name    : Domain.Recursive.eq_of_le_one_iff_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:56.165992+00:00
-- url     : https://prove2.me/theorems/fdd889f5-4bff-57bc-875c-2b744ecb1892
-- title:
--   Recursive: eq of le one iff one
-- statement:
--   Two `{0,1}`-bounded naturals agreeing on "`= 1`" are equal.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1023-L1027
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1023-L1027

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.eq_of_le_one_iff_one {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) (h : x = 1 ↔ y = 1) : x = y := by sorry
