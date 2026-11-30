-- Prove2me | Theorems.hex_e0.hex_4e.Thm_TDudley_sub_gaussian_max_diff_bound
-- name    : TDudley.sub_gaussian_max_diff_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:12.739152+00:00
-- url     : https://prove2.me/theorems/e04e55f2-d0f7-5959-916e-9aedb5c357d8
-- title:
--   TDudley: sub gaussian max diff bound
-- statement:
--   The TDudley construction uses the sub gaussian max diff bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1094-L1152
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1094-L1152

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

theorem TDudley.sub_gaussian_max_diff_bound
  {α : Type*} [MeasurableSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → α → ℝ}
  {U : Set α} (hU_fin : U.Finite) (hU_nonempty : U.Nonempty)
  {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
  (h_sg : ∀ u ∈ U, ∀ v ∈ U, IsSubGaussian (fun ω => X ω u - X ω v) σ_sq μ) :
  ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, X ω u - X ω v) ∂μ ≤ Real.sqrt (2 * σ_sq * Real.log (U.ncard ^ 2)) := by sorry
