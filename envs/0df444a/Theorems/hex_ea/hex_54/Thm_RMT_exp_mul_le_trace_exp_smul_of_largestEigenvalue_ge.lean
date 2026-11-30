-- Prove2me | Theorems.hex_ea.hex_54.Thm_RMT_exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge
-- name    : RMT.exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:07.198373+00:00
-- url     : https://prove2.me/theorems/ea546326-8533-53cf-aa27-03d69d0c8390
-- title:
--   RMT: exp mul le trace exp smul of largest Eigenvalue ge
-- statement:
--   Pointwise spectral domination used in HDP Step 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1752-L1763
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1752-L1763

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

theorem RMT.exp_mul_le_trace_exp_smul_of_largestEigenvalue_ge {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {l t : ℝ}
    (hl : 0 ≤ l) (hAt : matrixLargestEigenvalue hn A ≥ t) :
    Real.exp (l * t) ≤ Matrix.trace (NormedSpace.exp (l • A)) := by sorry
