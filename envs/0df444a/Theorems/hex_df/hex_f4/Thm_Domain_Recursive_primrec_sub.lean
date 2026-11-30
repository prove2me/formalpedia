-- Prove2me | Theorems.hex_df.hex_f4.Thm_Domain_Recursive_primrec_sub
-- name    : Domain.Recursive.primrec_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:59:46.704134+00:00
-- url     : https://prove2.me/theorems/dff4a275-5808-5815-af24-b0f2baa89ccb
-- title:
--   Recursive: primrec sub
-- statement:
--   Truncated subtraction is primitive recursive (choice-free; mathlib's `Nat.Primrec.sub` is
--   classical).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L280-L284
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L280-L284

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

theorem Domain.Recursive.primrec_sub : Nat.Primrec (Nat.unpaired (· - ·)) := by sorry
