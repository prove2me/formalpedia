-- Prove2me | Theorems.hex_f8.hex_67.Thm_Domain_Recursive_primrec_max_one
-- name    : Domain.Recursive.primrec_max_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:40:13.803441+00:00
-- url     : https://prove2.me/theorems/f867ca03-c14f-5fde-af2e-b03ecec66a48
-- title:
--   Recursive: primrec max one
-- statement:
--   `Nat.max n 1` is primitive recursive.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2153-L2157
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2153-L2157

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

theorem Domain.Recursive.primrec_max_one : Nat.Primrec (fun n => Nat.max n 1) := by sorry
