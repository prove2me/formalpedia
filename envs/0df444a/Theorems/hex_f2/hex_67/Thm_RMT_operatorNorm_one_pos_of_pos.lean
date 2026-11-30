-- Prove2me | Theorems.hex_f2.hex_67.Thm_RMT_operatorNorm_one_pos_of_pos
-- name    : RMT.operatorNorm_one_pos_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:58.033703+00:00
-- url     : https://prove2.me/theorems/f26764a3-7e1e-5f87-9edf-b36b98e46e7c
-- title:
--   RMT: operator Norm one pos of pos
-- statement:
--   The RMT construction uses the operator Norm one pos of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1785-L1800
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L1785-L1800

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

theorem RMT.operatorNorm_one_pos_of_pos {n : ℕ} (hn : 0 < n) :
    0 < HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) := by sorry
