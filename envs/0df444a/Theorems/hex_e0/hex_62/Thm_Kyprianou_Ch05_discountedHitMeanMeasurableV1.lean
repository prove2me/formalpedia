-- Prove2me | Theorems.hex_e0.hex_62.Thm_Kyprianou_Ch05_discountedHitMeanMeasurableV1
-- name    : Kyprianou.Ch05.discountedHitMeanMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:45:44.517049+00:00
-- url     : https://prove2.me/theorems/e062f7a8-9c46-42e8-8a64-2d49e224147d
-- title:
--   Jointly measurable path payoff representatives yield measurable spatial hitting means by Tonelli.
-- statement:
--   Jointly measurable path payoff representatives yield measurable spatial hitting means by Tonelli.
-- source:
--   Kyprianou (2006), Exercise 5.9; Bretagnolle (1971), Theorem 3

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitMeanMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : AEMeasurable (fun w t => X t w) P)
    (g : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞) (hg : Measurable g)
    (he : ∀ x : ℝ, ∀ᵐ w ∂P, g (x, fun t => X t w) =
      ⨆ t : Ioi (0 : ℝ≥0),
        if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) :
    Measurable (fun x : ℝ => ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) := by sorry
