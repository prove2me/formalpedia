-- Prove2me | Theorems.hex_e1.hex_79.Thm_ColomboGeneralK2_Odd_insertKnot_eq_knotAt
-- name    : ColomboGeneralK2.Odd.insertKnot_eq_knotAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:25.792272+00:00
-- url     : https://prove2.me/theorems/e1792118-d98a-5157-8541-593e4fda4152
-- title:
--   Odd: insert Knot eq knot At
-- statement:
--   The refined vector agrees with `knotAt` on its own index type.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L181-L186
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L181-L186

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

theorem ColomboGeneralK2.Odd.insertKnot_eq_knotAt {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ)
    (i : Fin (n + 1)) :
    insertKnot K τ i = knotAt (insertKnot K τ) (i : Nat) := by sorry
