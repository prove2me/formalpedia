-- Prove2me | Theorems.hex_ea.hex_59.Thm_Nikodym_LowerBound_monomial_mem_restrictTotalDegree_iff
-- name    : Nikodym.LowerBound.monomial_mem_restrictTotalDegree_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:00:40.108129+00:00
-- url     : https://prove2.me/theorems/ea593ee9-eeec-5b62-b426-70f4e4d70e24
-- title:
--   Lower Bound: monomial mem restrict Total Degree iff
-- statement:
--   Blueprint F01: a monomial with nonzero coefficient lies in `P_{d,≤t}` iff its exponent
--   vector has degree at most `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L167-L170
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PolynomialSpaces.lean#L167-L170

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.monomial_mem_restrictTotalDegree_iff {t : ℕ} {α : Fin d →₀ ℕ} {a : K} (ha : a ≠ 0) :
    (monomial α a : MvPolynomial (Fin d) K) ∈ restrictTotalDegree (Fin d) K t ↔ α.degree ≤ t := by sorry
