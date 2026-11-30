-- Prove2me | Theorems.hex_e4.hex_67.Thm_ColomboGeneralK2_Odd_splineOn_refineList
-- name    : ColomboGeneralK2.Odd.splineOn_refineList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:59.225987+00:00
-- url     : https://prove2.me/theorems/e4678845-f42d-4267-98c3-58119da31ec5
-- title:
--   Odd: spline On refine List
-- statement:
--   The Odd construction uses the spline On refine List property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L341-L424
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L341-L424

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.splineOn_refineList : ∀ {n : Nat} [NeZero n] (K : Fin n → ℝ) (hK : Monotone K),
    (L : List ℝ) → (k : Nat) → (i : Nat) → (hi : i < n - k - 1) → (y : ℝ) →
    splineOn K i k y = ∑ j : Fin (n + L.length - k - 1),
      refineList L K k ⟨i, hi⟩ j * splineOn (insertList L K) (j : Nat) k y := by sorry
