-- Prove2me | Theorems.hex_e3.hex_ee.Thm_PrimeGap186_insert_background
-- name    : PrimeGap186.insert_background
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:25:19.434278+00:00
-- url     : https://prove2.me/theorems/e3eecef1-0a7a-5094-92b9-8d87bfec1200
-- title:
--   Poisson insertion in the presence of a disjoint independent background
-- statement:
--   Suppose P decomposes as the law of a finite Poisson configuration plus an independent background measure charging no mass to a measurable set S. For every measurable nonnegative test of the whole configuration, the integral of the test times the mass in S equals the integral after adding a fresh atom to the whole configuration, weighted by that atom’s mass in S and integrated against the intensity.
-- source:
--   Single-band insertion subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/0a0a6d2b-57e3-5ea4-a661-e4d99801f56c . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal

namespace PrimeGap186

theorem insert_background (P B : Measure (FiniteMeasure ℝ)) (μ : FiniteMeasure ℝ)
    (S : Set ℝ) (hs : MeasurableSet S)
    (hb : ∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) S = 0)
    (hp : ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ a, g a ∂P) = ∫⁻ b, ∫⁻ c, g (c + b) ∂finitePoissonLaw μ ∂B)
    (f : FiniteMeasure ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a : FiniteMeasure ℝ, (a : Measure ℝ) S * f a ∂P) =
    ∫⁻ a, ∫⁻ u, let b := weightedEmpirical 1 (fun _ => u);
                  (b : Measure ℝ) S * f (b + a) ∂(μ : Measure ℝ) ∂P := by sorry

end PrimeGap186
