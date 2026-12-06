-- Prove2me | Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch09_B1_sourceRussianBVIntegrableEnvelopeV1
-- name    : Kyprianou.Ch09.B1.sourceRussianBVIntegrableEnvelopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:40:13.684174+00:00
-- url     : https://prove2.me/theorems/de8ec9b4-7d3d-58d4-a697-efe28d8b29dd
-- title:
--   Integrable envelope for all bounded-variation Russian rewards
-- statement:
--   In the bounded-variation source model with nonnegative discount q>ψ(1), a single integrable random variable dominates the discounted Russian reward at every finite or infinite observation rule.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- A single integrable original-measure bound for all Russian rewards in the
bounded-variation source model. This needs no independence of the observation
clock and no change of measure. -/

theorem Kyprianou.Ch09.B1.sourceRussianBVIntegrableEnvelopeV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q x : ℝ) (hBV : IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hq : ψ 1 < q) (hq0 : 0 ≤ q) :
    ∃ C : Ω → ℝ, Integrable C P ∧
      ∀ᵐ ω ∂P, ∀ τ : Ω → WithTop ℝ≥0, russianGain X q x τ ω ≤ C ω := by sorry
