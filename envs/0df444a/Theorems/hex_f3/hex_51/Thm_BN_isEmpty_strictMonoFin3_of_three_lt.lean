-- Prove2me | Theorems.hex_f3.hex_51.Thm_BN_isEmpty_strictMonoFin3_of_three_lt
-- name    : BN.isEmpty_strictMonoFin3_of_three_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:10:38.892724+00:00
-- url     : https://prove2.me/theorems/f3511144-7adb-5015-adfb-04d9c49509cf
-- title:
--   BN: is Empty strict Mono Fin3 of three lt
-- statement:
--   The BN construction uses the is Empty strict Mono Fin3 of three lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L110-L113
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L110-L113

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]

theorem BN.isEmpty_strictMonoFin3_of_three_lt {r : ℕ} (hr : 3 < r) :
    IsEmpty (StrictMonoFin3 r) := by sorry
