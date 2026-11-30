-- Prove2me | Theorems.hex_e9.hex_36.Thm_TDudley_integrable_basepoint_sup_of_subGaussian
-- name    : TDudley.integrable_basepoint_sup_of_subGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:37.599643+00:00
-- url     : https://prove2.me/theorems/e9360eee-e97b-5d7b-9b98-1eb130be5830
-- title:
--   TDudley: integrable basepoint sup of sub Gaussian
-- statement:
--   Finite basepoint suprema of sub-Gaussian increments are integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1631-L1640
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1631-L1640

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

theorem TDudley.integrable_basepoint_sup_of_subGaussian
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T)
  {u₀ : α} (hu₀ : u₀ ∈ U) :
  Integrable (fun ω => ⨆ u ∈ U, |X ω u - X ω u₀|) P := by sorry
