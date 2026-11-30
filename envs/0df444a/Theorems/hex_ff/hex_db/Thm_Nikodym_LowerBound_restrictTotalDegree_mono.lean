-- Prove2me | Theorems.hex_ff.hex_db.Thm_Nikodym_LowerBound_restrictTotalDegree_mono
-- name    : Nikodym.LowerBound.restrictTotalDegree_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:43.604656+00:00
-- url     : https://prove2.me/theorems/ffdb7b94-c00f-56f1-8cf2-c5296443e904
-- title:
--   Lower Bound: restrict Total Degree mono
-- statement:
--   Blueprint F01: the spaces `P_{d,≤t}` increase with `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L121-L123
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L121-L123

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.restrictTotalDegree_mono {s t : ℕ} (h : s ≤ t) :
    restrictTotalDegree (Fin d) K s ≤ restrictTotalDegree (Fin d) K t := by sorry
