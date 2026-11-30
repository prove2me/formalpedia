-- Prove2me | Theorems.hex_db.hex_fc.Thm_TDudley_sqrt_log_subsetENetCard_le_sqrtEntropy_half
-- name    : TDudley.sqrt_log_subsetENetCard_le_sqrtEntropy_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:47.137298+00:00
-- url     : https://prove2.me/theorems/dbfc7bf8-0c43-50e4-a93b-4619c47965f4
-- title:
--   TDudley: sqrt log subset ENet Card le sqrt Entropy half
-- statement:
--   The TDudley construction uses the sqrt log subset ENet Card le sqrt Entropy half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L2116-L2124
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L2116-L2124

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]

theorem TDudley.sqrt_log_subsetENetCard_le_sqrtEntropy_half
  {α : Type*} [PseudoMetricSpace α] {T : Set α}
  (hT_totallyBounded : TotallyBounded T) (h_T_nonempty : T.Nonempty)
  {ε : ℝ} (hε : 0 < ε) :
  Real.sqrt (Real.log (TDudley.subsetENetCard T ε)) ≤ sqrtEntropy (ε / 2) T := by sorry
