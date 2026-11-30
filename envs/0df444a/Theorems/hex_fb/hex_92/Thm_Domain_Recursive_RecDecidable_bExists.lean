-- Prove2me | Theorems.hex_fb.hex_92.Thm_Domain_Recursive_RecDecidable_bExists
-- name    : Domain.Recursive.RecDecidable.bExists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:03.507217+00:00
-- url     : https://prove2.me/theorems/fb92af33-6559-5935-9cd2-ae4cdccba85c
-- title:
--   Rec Decidable: b Exists
-- statement:
--   **Bounded existential quantifier preserves recursive decidability.** Mirrors
--   `RecDecidable.bForall`, swapping `bForallFn` for `bExistsFn`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1144-L1161
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1144-L1161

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

theorem Domain.Recursive.RecDecidable.bExists {p : ℕ → Prop} (hp : RecDecidable p) {bound : ℕ → ℕ}
    (hb : Nat.Primrec bound) :
    RecDecidable (fun n => ∃ i, i < bound n ∧ p (Nat.pair i n)) := by sorry
