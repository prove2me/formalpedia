-- Prove2me | Theorems.hex_ec.hex_82.Thm_Nikodym_Scaffold_D_succ
-- name    : Nikodym.Scaffold.D_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:39:24.800469+00:00
-- url     : https://prove2.me/theorems/ec828a1e-b939-58a9-aa92-e43fdbfaa223
-- title:
--   Scaffold: D succ
-- statement:
--   Blueprint D01: shifting the radices, `D Q i.succ = Q 0 * D (Fin.tail Q) i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L134-L138
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L134-L138

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.D_succ (Q : Fin (k + 1) → ℕ) (i : Fin k) : D Q i.succ = Q 0 * D (Fin.tail Q) i := by sorry
