-- Prove2me | Theorems.hex_ff.hex_5b.Thm_Nikodym_LowerBound_PrivateFamily_eq_of_lineIdeal_le_pointIdeal
-- name    : Nikodym.LowerBound.PrivateFamily.eq_of_lineIdeal_le_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:09:52.865696+00:00
-- url     : https://prove2.me/theorems/ff5b7204-a934-563a-a83b-31232672244e
-- title:
--   Private Family: eq of line Ideal le point Ideal
-- statement:
--   Blueprint F05: the anchor of `f` lies on the (extended) line of `e` only if `f = e`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L104-L106
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L104-L106

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
variable [Algebra F K]

theorem Nikodym.LowerBound.PrivateFamily.eq_of_lineIdeal_le_pointIdeal {e f : E}
    (h : P.lineIdeal (K := K) e ≤ pointIdeal (liftPt (P.b f))) : f = e := by sorry
