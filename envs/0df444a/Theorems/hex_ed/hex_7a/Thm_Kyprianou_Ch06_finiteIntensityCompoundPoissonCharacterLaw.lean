-- Prove2me | Theorems.hex_ed.hex_7a.Thm_Kyprianou_Ch06_finiteIntensityCompoundPoissonCharacterLaw
-- name    : Kyprianou.Ch06.finiteIntensityCompoundPoissonCharacterLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:18:05.373935+00:00
-- url     : https://prove2.me/theorems/ed7a212a-f74b-5252-89a2-e72531a973ed
-- title:
--   Finite-intensity compound Poisson character law
-- statement:
--   Construct the compound Poisson probability measure on an additive commutative monoid using the exponential series of weighted finite product pushforwards, and evaluate every bounded multiplicative character.
-- source:
--   Kyprianou (2006), Chapter 6

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory
open scoped BigOperators ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteIntensityCompoundPoissonCharacterLaw {E : Type} [MeasurableSpace E] [AddCommMonoid E]
    [MeasurableAdd₂ E] (Λ : Measure E) [IsFiniteMeasure Λ] :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧
      ∀ f : E → Complex, Measurable f → (∀ x, ‖f x‖ ≤ 1) →
        f 0 = 1 → (∀ x y, f (x+y) = f x * f y) →
        (∫ x, f x ∂ν) = Complex.exp (∫ x, (f x - 1) ∂Λ) := by
  sorry
end Kyprianou.Ch06
