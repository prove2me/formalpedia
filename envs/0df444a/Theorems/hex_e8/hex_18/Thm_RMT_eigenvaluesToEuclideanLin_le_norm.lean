-- Prove2me | Theorems.hex_e8.hex_18.Thm_RMT_eigenvaluesToEuclideanLin_le_norm
-- name    : RMT.eigenvaluesToEuclideanLin_le_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:52.991635+00:00
-- url     : https://prove2.me/theorems/e818c08b-b4e4-566f-bb03-bf6516c5f387
-- title:
--   RMT: eigenvalues To Euclidean Lin le norm
-- statement:
--   Every Hermitian eigenvalue is bounded above by the L2 operator norm.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1503-L1524
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1503-L1524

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

theorem RMT.eigenvaluesToEuclideanLin_le_norm {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin n))) :
    hA.eigenvaluesToEuclideanLin i ≤ ‖A‖ := by sorry
