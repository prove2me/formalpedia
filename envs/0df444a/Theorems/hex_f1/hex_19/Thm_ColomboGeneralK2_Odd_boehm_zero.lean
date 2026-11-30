-- Prove2me | Theorems.hex_f1.hex_19.Thm_ColomboGeneralK2_Odd_boehm_zero
-- name    : ColomboGeneralK2.Odd.boehm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:28.82302+00:00
-- url     : https://prove2.me/theorems/f1195827-2624-4779-810b-df612bbe8687
-- title:
--   Odd: boehm zero
-- statement:
--   Boehm identity, degree zero.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L281-L349
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L281-L349

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.boehm_zero {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (i : Nat) (x : ℝ) (hbound : i + 2 ≤ n) :
    splineOn K i 0 x = aCoeff K τ i 0 * splineOn (insertKnot K τ) i 0 x
      + bCoeff K τ i 0 * splineOn (insertKnot K τ) (i + 1) 0 x := by sorry
