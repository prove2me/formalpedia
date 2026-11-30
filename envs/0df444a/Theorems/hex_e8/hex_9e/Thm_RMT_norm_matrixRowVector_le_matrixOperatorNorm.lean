-- Prove2me | Theorems.hex_e8.hex_9e.Thm_RMT_norm_matrixRowVector_le_matrixOperatorNorm
-- name    : RMT.norm_matrixRowVector_le_matrixOperatorNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:24.707372+00:00
-- url     : https://prove2.me/theorems/e89e9089-b223-5d85-b8ba-82e79a28e4b1
-- title:
--   RMT: norm matrix Row Vector le matrix Operator Norm
-- statement:
--   The RMT construction uses the norm matrix Row Vector le matrix Operator Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1687-L1695
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1687-L1695

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.norm_matrixRowVector_le_matrixOperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖matrixRowVector A i‖ ≤ matrixOperatorNorm A := by sorry
