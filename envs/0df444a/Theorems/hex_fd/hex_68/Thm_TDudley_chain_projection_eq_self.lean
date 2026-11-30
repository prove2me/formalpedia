-- Prove2me | Theorems.hex_fd.hex_68.Thm_TDudley_chain_projection_eq_self
-- name    : TDudley.chain_projection_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:40:52.761798+00:00
-- url     : https://prove2.me/theorems/fd68a96a-7c78-5a77-a029-d38b627045e8
-- title:
--   TDudley: chain projection eq self
-- statement:
--   The TDudley construction uses the chain projection eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L595-L597
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L595-L597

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

theorem TDudley.chain_projection_eq_self {α : Type*} (L : ℕ) (pi_map : ℕ → α → α) (u : α) :
  chain_projection L pi_map u L = u := by sorry
