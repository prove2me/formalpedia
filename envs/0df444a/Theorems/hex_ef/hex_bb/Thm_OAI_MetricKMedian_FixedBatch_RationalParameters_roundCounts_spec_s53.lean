-- Prove2me | Theorems.hex_ef.hex_bb.Thm_OAI_MetricKMedian_FixedBatch_RationalParameters_roundCounts_spec_s53
-- name    : OAI.MetricKMedian.FixedBatch.RationalParameters.roundCounts_spec_s53
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-31T06:38:34.885369+00:00
-- url     : https://prove2.me/theorems/efbb98e9-5219-4280-9871-f15f49bca4f1
-- title:
--   OAI.MetricKMedian.FixedBatch.RationalParameters.roundCounts_spec_s53: intermediate lemma from OpenAI, The approximation threshold for metric k-median (result family 125)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.MetricKMedian.threshold`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The approximation threshold for metric k-median (result family 125)*, OpenAI Math Release, September 24, 2026, result family 125, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.MetricKMedian.FixedBatch.RationalParameters.roundCounts_spec` of [lean/OAI/Combinatorics/KMedian/Geometry/RationalGridRound.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Geometry/RationalGridRound.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.MetricKMedian.FixedBatch.RationalParameters`, with `open Finset PhysicalPotential CopyState RationalPhysicalKernel Completion.Rational`, `open Preparation.RationalNearest`):
--
--   ```lean
--   theorem roundCounts_spec_s53 (hτ : τ<1) (hj : 0<j)
--       (d₀ : F → F → ℚ) (d : Fin j → F → ℚ)
--       (location : F → X) (client : Fin j → X)
--       (hd₀ : ∀ f a, dist (location f) (location a)=(d₀ f a:ℝ))
--       (hd : ∀ c f, dist (client c) (location f)=(d c f:ℝ))
--       (n : F → ℕ) (hn : ∀ a, n a ≤ q.Δ) (hm : 1 ≤ ∑ a, (q.g:ℝ)*(n a:ℝ))
--       (r : Fin j → F → ℝ) (hr0 : ∀ c a, 0 ≤ r c a)
--       (hr1 : ∀ c a, r c a ≤ (q.g:ℝ)*(n a:ℝ)) (hrsum : ∀ c, ∑ a, r c a=1) :
--       ∃ O : Finset F, q.roundCounts d₀ d n=some O ∧ O.Nonempty ∧
--         (O.card:ℝ) ≤ (∑ a, (q.g:ℝ)*(n a:ℝ))+(q.allowance:ℝ) ∧
--         (score d O:ℝ) ≤ ((1+2/Real.exp 1+τ)/(1-τ))*(∑ c,∑ a, r c a*(d c a:ℝ))
--   ```
--
--   **Definitions.** The statement is written with `OAI.MetricKMedian.Completion.Rational.score` (definitions bundle `OAIQ053K002` of this split); `OAI.MetricKMedian.FixedBatch.RationalParameters` and `OAI.MetricKMedian.FixedBatch.RationalParameters.allowance` (definitions bundle `OAIQ053K015` of this split); `OAI.MetricKMedian.FixedBatch.RationalParameters.roundCounts` (definitions bundle `OAIQ053K039` of this split).
--
--   **Used by.** The proof of `OAI.MetricKMedian.Preparation.RationalSuppliers.Data.scan_feasible_s53` of this split imports it.
-- source:
--   OpenAI, The approximation threshold for metric k-median (result family 125), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 125; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-Approximation-Threshold-for-Metric-k-Median-September-24-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/KMedian/Geometry/RationalGridRound.lean (declaration OAI.MetricKMedian.FixedBatch.RationalParameters.roundCounts_spec)

import Mathlib
import Definitions.hex_93.hex_bd.Def_OAIQ053K039

section

attribute [-instance] _root_.OAI.MetricKMedian.Complexity.FiniteComposition.Thread.alphabetFinite
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace MetricKMedian.FixedBatch.RationalParameters
open Finset PhysicalPotential CopyState RationalPhysicalKernel Completion.Rational
open Preparation.RationalNearest
variable {τ : ℝ} (q : RationalParameters τ)
variable {F X : Type} [LinearOrder F] [PseudoMetricSpace X] {j : ℕ}

variable [Fintype F]

attribute [local instance] OAI.MetricKMedian.FixedBatch.RationalParameters.rationalGridRoundCopyOrder
theorem roundCounts_spec_s53 (hτ : τ<1) (hj : 0<j)
    (d₀ : F → F → ℚ) (d : Fin j → F → ℚ)
    (location : F → X) (client : Fin j → X)
    (hd₀ : ∀ f a, dist (location f) (location a)=(d₀ f a:ℝ))
    (hd : ∀ c f, dist (client c) (location f)=(d c f:ℝ))
    (n : F → ℕ) (hn : ∀ a, n a ≤ q.Δ) (hm : 1 ≤ ∑ a, (q.g:ℝ)*(n a:ℝ))
    (r : Fin j → F → ℝ) (hr0 : ∀ c a, 0 ≤ r c a)
    (hr1 : ∀ c a, r c a ≤ (q.g:ℝ)*(n a:ℝ)) (hrsum : ∀ c, ∑ a, r c a=1) :
    ∃ O : Finset F, q.roundCounts d₀ d n=some O ∧ O.Nonempty ∧
      (O.card:ℝ) ≤ (∑ a, (q.g:ℝ)*(n a:ℝ))+(q.allowance:ℝ) ∧
      (score d O:ℝ) ≤ ((1+2/Real.exp 1+τ)/(1-τ))*(∑ c,∑ a, r c a*(d c a:ℝ)) := by
  sorry

end MetricKMedian.FixedBatch.RationalParameters
end

end OAI
end
