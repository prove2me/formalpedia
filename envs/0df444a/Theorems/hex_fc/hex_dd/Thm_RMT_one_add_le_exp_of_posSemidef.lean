-- Prove2me | Theorems.hex_fc.hex_dd.Thm_RMT_one_add_le_exp_of_posSemidef
-- name    : RMT.one_add_le_exp_of_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:29.581685+00:00
-- url     : https://prove2.me/theorems/fcdd72dd-2ec1-5863-95b8-dd78fc719195
-- title:
--   RMT: one add le exp of pos Semidef
-- statement:
--   Matrix version of the scalar bound `1 + x ≤ exp x` on positive semidefinite matrices.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1118-L1138
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L1118-L1138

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

theorem RMT.one_add_le_exp_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    1 + A ≤ NormedSpace.exp A := by sorry
