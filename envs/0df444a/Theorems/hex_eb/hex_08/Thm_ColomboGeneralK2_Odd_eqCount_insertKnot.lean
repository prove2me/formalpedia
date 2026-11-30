-- Prove2me | Theorems.hex_eb.hex_08.Thm_ColomboGeneralK2_Odd_eqCount_insertKnot
-- name    : ColomboGeneralK2.Odd.eqCount_insertKnot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:58:00.478427+00:00
-- url     : https://prove2.me/theorems/eb08a19c-3fd6-5dbc-92b0-0b9d433da26e
-- title:
--   Odd: eq Count insert Knot
-- statement:
--   Inserting one value changes the equality count only when it equals τ.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L815-L856
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L815-L856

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

theorem ColomboGeneralK2.Odd.eqCount_insertKnot {n : Nat} [NeZero n] (K : Fin n → ℝ) (σ τ : ℝ) :
    eqCount (insertKnot K σ) τ = eqCount K τ + (if σ = τ then 1 else 0) := by sorry
