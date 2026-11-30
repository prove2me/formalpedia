-- Prove2me | Theorems.hex_f5.hex_94.Thm_TDudley_sSup_abs_eq_sSup_of_symmetric
-- name    : TDudley.sSup_abs_eq_sSup_of_symmetric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:41:16.97888+00:00
-- url     : https://prove2.me/theorems/f594d286-1290-581e-87e5-7d7a1114bf4f
-- title:
--   TDudley: s Sup abs eq s Sup of symmetric
-- statement:
--   The TDudley construction uses the s Sup abs eq s Sup of symmetric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1175-L1184
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/TDudley.lean#L1175-L1184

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

theorem TDudley.sSup_abs_eq_sSup_of_symmetric
  {S : Set ℝ} (hS_nonempty : S.Nonempty) (hS_bdd : BddAbove S)
  (hS_symm : ∀ x ∈ S, -x ∈ S) :
  sSup (Set.image abs S) = sSup S := by sorry
