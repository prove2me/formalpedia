-- Prove2me | Theorems.hex_f1.hex_0d.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_ne_top
-- name    : Nikodym.LowerBound.PrivateFamily.lineIdeal_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:00:00.526052+00:00
-- url     : https://prove2.me/theorems/f10d5c5a-d1b8-52b5-9cd1-6275d96a26d2
-- title:
--   Private Family: line Ideal ne top
-- statement:
--   Blueprint F05: the line ideal of the `e`-th line is proper.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L85-L86
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L85-L86

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_ff.hex_1f.Thm_Nikodym_LowerBound_lineIdeal_ne_top

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.lineIdeal_ne_top (e : E) : P.lineIdeal (K := K) e ≠ ⊤ := by sorry
