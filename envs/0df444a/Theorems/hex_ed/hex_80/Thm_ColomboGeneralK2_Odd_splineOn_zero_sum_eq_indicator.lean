-- Prove2me | Theorems.hex_ed.hex_80.Thm_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator
-- name    : ColomboGeneralK2.Odd.splineOn_zero_sum_eq_indicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:21.597374+00:00
-- url     : https://prove2.me/theorems/ed809f02-f660-5bea-ac9d-65ff9d5b1826
-- title:
--   Odd: spline On zero sum eq indicator
-- statement:
--   Degree-zero partition of unity on the half-open hull.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L256-L296
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L256-L296

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.splineOn_zero_sum_eq_indicator (n : Nat) {K : Fin (n + 1) → ℝ}
    (hK : Monotone K) (y : ℝ) :
    (∑ i : Fin n, splineOn K i 0 y) =
      if knotAt K 0 ≤ y ∧ y < knotAt K n then 1 else 0 := by sorry
