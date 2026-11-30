-- Prove2me | Theorems.hex_e4.hex_79.Thm_Nikodym_Scaffold_Q_dvd_D
-- name    : Nikodym.Scaffold.Q_dvd_D
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:58:37.336859+00:00
-- url     : https://prove2.me/theorems/e4791106-84ab-595a-a70a-db7c3ad126e2
-- title:
--   Scaffold: Q dvd D
-- statement:
--   Blueprint D01: `Q j ∣ D Q i` for `j < i`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L149-L150
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean#L149-L150

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}

theorem Nikodym.Scaffold.Q_dvd_D (Q : Fin k → ℕ) {i j : Fin k} (hji : j < i) : Q j ∣ D Q i := by sorry
