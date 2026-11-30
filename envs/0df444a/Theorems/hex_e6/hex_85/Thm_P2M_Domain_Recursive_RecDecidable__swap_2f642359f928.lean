-- Prove2me | Theorems.hex_e6.hex_85.Thm_P2M_Domain_Recursive_RecDecidable__swap_2f642359f928
-- name    : P2M_Domain_Recursive_RecDecidable__swap_2f642359f928
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:55:04.672777+00:00
-- url     : https://prove2.me/theorems/e685568e-2b2d-5ca3-af69-bd5a8a6ff72b
-- title:
--   P2 M Domain Recursive Rec Decidable  swap 2f642359f928: P2 M Domain Recursive Rec Decidable  swap 2f642359f928
-- statement:
--   **Swap the two arguments** of a recursively decidable binary relation.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1830-L1835
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1830-L1835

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

theorem P2M_Domain_Recursive_RecDecidable__swap_2f642359f928 {r : ℕ → ℕ → Prop} (hr : RecDecidable₂ r) :
    RecDecidable₂ (fun a b => r b a) := by sorry

alias «Domain».«Recursive».«RecDecidable₂».«swap» := P2M_Domain_Recursive_RecDecidable__swap_2f642359f928
