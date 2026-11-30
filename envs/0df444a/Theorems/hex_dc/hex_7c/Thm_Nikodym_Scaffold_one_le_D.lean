-- Prove2me | Theorems.hex_dc.hex_7c.Thm_Nikodym_Scaffold_one_le_D
-- name    : Nikodym.Scaffold.one_le_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:47.713695+00:00
-- url     : https://prove2.me/theorems/dc7c7cad-b3ef-4db6-9a33-8513ba7eb5c1
-- title:
--   Scaffold: one le D
-- statement:
--   Blueprint D01: `1 ≤ D Q i` when all radices are `≥ 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L164-L165
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L164-L165

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.one_le_D (Q : Fin k → ℕ) (hQ : ∀ i, 1 ≤ Q i) (i : Fin k) : 1 ≤ D Q i := by sorry
