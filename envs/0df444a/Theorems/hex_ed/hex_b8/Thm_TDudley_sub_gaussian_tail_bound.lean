-- Prove2me | Theorems.hex_ed.hex_b8.Thm_TDudley_sub_gaussian_tail_bound
-- name    : TDudley.sub_gaussian_tail_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:05:50.706087+00:00
-- url     : https://prove2.me/theorems/edb8f44f-484b-58da-97ac-09aaa7abd0d3
-- title:
--   TDudley: sub gaussian tail bound
-- statement:
--   The TDudley construction uses the sub gaussian tail bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L129-L136
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L129-L136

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
open TDudley

theorem TDudley.sub_gaussian_tail_bound {α : Type*} [MeasurableSpace α]
  {X : α → ℝ} {σ_sq : ℝ} {μ : Measure α} [IsFiniteMeasure μ]
  (h_sg : IsSubGaussian X σ_sq μ) (t : ℝ) (ht : 0 ≤ t) :
  μ.real {x | t ≤ X x} ≤ Real.exp (-t^2 / (2 * σ_sq)) := by sorry
