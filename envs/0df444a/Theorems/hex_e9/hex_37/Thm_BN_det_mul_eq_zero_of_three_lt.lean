-- Prove2me | Theorems.hex_e9.hex_37.Thm_BN_det_mul_eq_zero_of_three_lt
-- name    : BN.det_mul_eq_zero_of_three_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:56:23.45805+00:00
-- url     : https://prove2.me/theorems/e93765da-ca33-403c-98a2-53a8f93f5f21
-- title:
--   BN: det mul eq zero of three lt
-- statement:
--   The BN construction uses the det mul eq zero of three lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L102-L108
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L102-L108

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

theorem BN.det_mul_eq_zero_of_three_lt {r : ℕ} (hr : 3 < r)
    (P : Matrix (Fin r) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin r) ℝ) :
    (P * Q).det = 0 := by sorry
