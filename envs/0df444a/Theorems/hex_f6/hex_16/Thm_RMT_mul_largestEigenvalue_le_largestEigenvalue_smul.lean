-- Prove2me | Theorems.hex_f6.hex_16.Thm_RMT_mul_largestEigenvalue_le_largestEigenvalue_smul
-- name    : RMT.mul_largestEigenvalue_le_largestEigenvalue_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:02.862072+00:00
-- url     : https://prove2.me/theorems/f6162b5c-6eda-5a48-b46f-c97be731b90c
-- title:
--   RMT: mul largest Eigenvalue le largest Eigenvalue smul
-- statement:
--   The largest eigenvalue of `l • A` is at least `l` times the largest eigenvalue of `A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1704-L1748
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1704-L1748

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]

theorem RMT.mul_largestEigenvalue_le_largestEigenvalue_smul {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (l : ℝ) :
    l * matrixLargestEigenvalue hn A ≤ matrixLargestEigenvalue hn (l • A) := by sorry
