-- Prove2me | Theorems.hex_ff.hex_52.Thm_PrimeGap186_trial_restricted_band_decomposition
-- name    : PrimeGap186.trial_restricted_band_decomposition
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:27:20.837366+00:00
-- url     : https://prove2.me/theorems/ff52514c-7221-5133-8612-32f3cf5d5b4c
-- title:
--   Independent splitting of a capped fragment law across one dyadic band
-- statement:
--   On restricting the physical fragment measure to configurations with no atom above the energy cap, split off any one dyadic band. The selected component has the finite Poisson law with intensity du/u on the intersection of the band and the allowed interval. The remaining measure charges no mass in that band almost surely. It absorbs the normalization and the probability of satisfying the cap, so it need not be a probability measure. The factorization is expressed for arbitrary nonnegative measurable tests.
-- source:
--   Single-band insertion subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/0a0a6d2b-57e3-5ea4-a661-e4d99801f56c . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal

namespace PrimeGap186

theorem trial_restricted_band_decomposition :
    let ν := fun k : ℕ => trialPhysicalMeasure.restrict
      {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ n : ℕ,
      let lo := (1/2:ℝ)^(n+1)
      let hi := (1/2:ℝ)^n
      ∃ (B : Measure (FiniteMeasure ℝ)) (μ : FiniteMeasure ℝ),
        (μ : Measure ℝ) = (volume.restrict (Set.Ioc lo (min hi ((k:ℝ)*(trialMesh:ℝ))))).withDensity
          (fun u : ℝ => ENNReal.ofReal (1 / u)) ∧
        (∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) (Set.Ioc lo hi) = 0) ∧
        ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
          (∫⁻ a, g a ∂ν k) = ∫⁻ b, ∫⁻ c, g (c + b) ∂finitePoissonLaw μ ∂B := by sorry

end PrimeGap186
