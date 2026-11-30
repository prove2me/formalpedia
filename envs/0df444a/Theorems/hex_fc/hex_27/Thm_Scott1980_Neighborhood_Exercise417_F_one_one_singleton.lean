-- Prove2me | Theorems.hex_fc.hex_27.Thm_Scott1980_Neighborhood_Exercise417_F_one_one_singleton
-- name    : Scott1980.Neighborhood.Exercise417.F_one_one_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:25:23.008209+00:00
-- url     : https://prove2.me/theorems/fc273451-15bc-4aba-b541-028549d2b420
-- title:
--   Exercise417: F one one singleton
-- statement:
--   `{1}` is a fixed point of `F 1 1`: `{1} ∪ {1, 1} ∪ {1}·{1} = {1}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean#L125-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise417.lean#L125-L128

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Definitions.hex_85.hex_e6.Def_Scott1980_Neighborhood_Exercise417
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise417
open Pointwise
open Scott1980.Neighborhood.Exercise414
variable {S : Type*} [Monoid S]

theorem Scott1980.Neighborhood.Exercise417.F_one_one_singleton : F (1 : ℕ) 1 ({1} : Set ℕ) = {1} := by sorry
