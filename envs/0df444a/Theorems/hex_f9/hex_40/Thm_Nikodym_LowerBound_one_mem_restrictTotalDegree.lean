-- Prove2me | Theorems.hex_f9.hex_40.Thm_Nikodym_LowerBound_one_mem_restrictTotalDegree
-- name    : Nikodym.LowerBound.one_mem_restrictTotalDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:44.314773+00:00
-- url     : https://prove2.me/theorems/f94077f5-8c90-42cc-9ac9-bcd6bcc09820
-- title:
--   Lower Bound: one mem restrict Total Degree
-- statement:
--   Blueprint F01: `1 ∈ P_{d,≤t}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L149-L151
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L149-L151

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.one_mem_restrictTotalDegree (t : ℕ) :
    (1 : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t := by sorry
