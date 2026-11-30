-- Prove2me | Theorems.hex_fc.hex_ac.Thm_ColomboGeneralK2_Odd_refineMatrix_isTotallyNonnegative
-- name    : ColomboGeneralK2.Odd.refineMatrix_isTotallyNonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:11.953191+00:00
-- url     : https://prove2.me/theorems/fcac952b-746c-5bb8-8d6e-e1dcc2e62b41
-- title:
--   Odd: refine Matrix is Totally Nonnegative
-- statement:
--   The one-step refinement matrix is totally nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L1011-L1034
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L1011-L1034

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

theorem ColomboGeneralK2.Odd.refineMatrix_isTotallyNonnegative {n : Nat} [NeZero n] {K : Fin n → ℝ}
    (hK : Monotone K) (τ : ℝ) (k : Nat) :
    IsTotallyNonnegative (refineMatrix K τ k) := by sorry
