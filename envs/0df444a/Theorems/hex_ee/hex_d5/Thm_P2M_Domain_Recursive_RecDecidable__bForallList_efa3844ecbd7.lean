-- Prove2me | Theorems.hex_ee.hex_d5.Thm_P2M_Domain_Recursive_RecDecidable__bForallList_efa3844ecbd7
-- name    : P2M_Domain_Recursive_RecDecidable__bForallList_efa3844ecbd7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:55:36.273641+00:00
-- url     : https://prove2.me/theorems/eed55787-72ea-4020-a710-8e83086d28e8
-- title:
--   P2 M Domain Recursive Rec Decidable  b Forall List efa3844ecbd7: P2 M Domain Recursive Rec Decidable  b Forall List efa3844ecbd7
-- statement:
--   **Bounded `∀` over a coded list preserves recursive decidability.** If `q` is a recursively
--   decidable binary relation then `fun c p => ∀ e ∈ decodeList c, q e p` is too (the list is coded by
--   the first argument, `p` is a free parameter). Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1805-L1814
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1805-L1814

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

theorem P2M_Domain_Recursive_RecDecidable__bForallList_efa3844ecbd7 {q : ℕ → ℕ → Prop} (hq : RecDecidable₂ q) :
    RecDecidable₂ (fun c p => ∀ e ∈ decodeList c, q e p) := by sorry

alias «Domain».«Recursive».«RecDecidable₂».«bForallList» := P2M_Domain_Recursive_RecDecidable__bForallList_efa3844ecbd7
