-- Prove2me | Theorems.hex_e8.hex_d5.Thm_ColomboGeneralK2_Odd_refineMatrix_sum_collapse
-- name    : ColomboGeneralK2.Odd.refineMatrix_sum_collapse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:21.369106+00:00
-- url     : https://prove2.me/theorems/e8d50893-1aa9-5f82-8207-dd4513585412
-- title:
--   Odd: refine Matrix sum collapse
-- statement:
--   The two nonzero entries of a row of `refineMatrix`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L225-L254
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L225-L254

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

theorem ColomboGeneralK2.Odd.refineMatrix_sum_collapse {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (k : Nat)
    (g : Nat → ℝ) (i : Nat) (hi : i < n - k - 1) :
    (∑ u : Fin (n - k), refineMatrix K τ k ⟨i, hi⟩ u * g (u : Nat)) =
      aCoeff K τ i k * g i + bCoeff K τ i k * g (i + 1) := by sorry
