-- Prove2me | Theorems.hex_eb.hex_85.Thm_entropyIntegralENNReal_mono_set_of_totallyBounded
-- name    : entropyIntegralENNReal_mono_set_of_totallyBounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:07:52.996134+00:00
-- url     : https://prove2.me/theorems/eb854060-54bb-5dd1-a3be-77b941eb1baa
-- title:
--   entropy Integral ENNReal mono set of totally Bounded: entropy Integral ENNReal mono set of totally Bounded
-- statement:
--   Entropy integral ENNReal is monotone in the set for totally bounded sets.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L468-L473
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MetricEntropy.lean#L468-L473

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem entropyIntegralENNReal_mono_set_of_totallyBounded {s₁ s₂ : Set A} {D : ℝ}
    (hsub : s₁ ⊆ s₂) (hs₂ : TotallyBounded s₂) :
    entropyIntegralENNReal s₁ D ≤ entropyIntegralENNReal s₂ D := by sorry
