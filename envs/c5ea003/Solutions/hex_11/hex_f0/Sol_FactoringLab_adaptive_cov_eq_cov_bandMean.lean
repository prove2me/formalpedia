-- Prove2me | solution 1 for FactoringLab.adaptive_cov_eq_cov_bandMean
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T15:15:29.891249+00:00
-- url     : https://prove2.me/submissions/1b73bfb8-aa89-480d-a719-44631c975bab

-- Sol generated from Probability/AdaptiveBarrier.lean
import Mathlib
import Definitions.hex_2f.hex_d2.Def_Probability_AdaptiveBarrier
import Definitions.hex_17.hex_4b.Def_Probability_StructuralOrthogonality
import Theorems.hex_45.hex_93.Thm_FactoringLab_DTree_bandMeasurable_eval
import Theorems.hex_68.hex_5a.Thm_FactoringLab_cov_eq_cov_bandMean
import Theorems.hex_35.hex_a2.Thm_FactoringLab_factors_through_band
/-
# The Adaptive Barrier (Factoring Lab, Phase A v19c — cycle 2)

Closing **Conjecture 5** of `FUTURE_DIRECTIONS.md`: *the structural-orthogonality
barrier is closed under adaptivity.*

The previous cycle proved that no invariant `g ∘ n` computable from the band
label alone predicts the target better than the band mean
(`FactoringLab.bandMean_is_best_predictor`), and that arbitrary *fixed*
nonlinear aggregation `Φ(w₁, …, w_m)` of finitely many free witnesses stays
`N`-only (`FactoringLab.aggregation_no_better_than_bandMean`).

An obvious escape route is *adaptivity*: run an `N`-only test, and depending on
its outcome run a different test, and so on, finally emitting a candidate
factor.  This file formalizes such a strategy as a finite **decision tree**
whose internal tests and whose leaf outputs are band-measurable, and proves:

* `FactoringLab.DTree.bandMeasurable_eval` — the value computed by such a tree
  is itself band-measurable (structural induction on the tree);
* `FactoringLab.factors_through_band` — every band-measurable function factors
  as `g ∘ n` for some `g : κ → ℝ`;
* `FactoringLab.adaptive_structural_orthogonality` — the output of any such
  tree is orthogonal to the residual `Y − E[Y | n]`;
* `FactoringLab.adaptive_barrier` — no such tree beats the band mean, *for any
  depth and any branching*; the excess error is again exactly the squared
  deviation from the band mean (`adaptive_sq_error_decomposition`);
* `FactoringLab.adaptive_cov_eq_cov_bandMean` and
  `FactoringLab.adaptive_nearEqualN_test` — the near-equal-`N` test applies
  verbatim to adaptive strategies: constant band means force covariance `0`.

Boundary (Stage 4, adversarial review).  The band-measurability hypothesis is
not decorative: `FactoringLab.adaptive_barrier_fails_without_bandMeasurable`
exhibits a two-point population and a depth-`0` tree which attains error `0`
while the band mean has error `1/2`.

Finally `FactoringLab.witnessTree_bandMeasurable` shows the hypothesis is met
by the strategies the framework is about: any tree whose tests are threshold
comparisons of free witnesses `w : κ → ℝ` and whose leaves are `N`-only
invariants is band-measurable, so the barrier covers the whole adaptive
free-witness family.
-/

open Finset

open FactoringLab

variable {ι κ : Type*}

/-! ## 1.  Band-measurable functions -/






/-! ## 2.  Adaptive strategies as decision trees -/


open DTree






/-- The output of an `N`-only adaptive strategy is a fixed `N`-only invariant:
adaptivity buys no new functions. -/
theorem adaptive_is_N_only (Ω : Finset ι) (n : ι → κ) (t : DTree ι)
    (ht : t.BandOnly Ω n) : ∃ g : κ → ℝ, ∀ i ∈ Ω, t.eval i = g (n i) :=
  factors_through_band Ω n t.eval (DTree.bandMeasurable_eval Ω n t ht)

/-! ## 3.  The adaptive barrier -/







/-! ## 4.  The hypothesis is met by adaptive free-witness strategies -/




/-! ## 5.  Boundary: band-measurability cannot be dropped -/



open FactoringLab in
theorem solution[DecidableEq κ]
    (Ω : Finset ι) (n : ι → κ) (Y : ι → ℝ)
    (t : DTree ι) (ht : t.BandOnly Ω n) :
    cov Ω t.eval Y = cov Ω t.eval (bandMean Ω n Y) := by
  obtain ⟨g, hg⟩ := adaptive_is_N_only Ω n t ht
  have hL : cov Ω t.eval Y = cov Ω (fun i => g (n i)) Y := by
    unfold cov FactoringLab.expect
    rw [Finset.sum_congr rfl (fun i hi => by rw [hg i hi] :
        ∀ i ∈ Ω, t.eval i * Y i = g (n i) * Y i),
      Finset.sum_congr rfl (fun i hi => hg i hi : ∀ i ∈ Ω, t.eval i = g (n i))]
  have hR : cov Ω t.eval (bandMean Ω n Y) = cov Ω (fun i => g (n i)) (bandMean Ω n Y) := by
    unfold cov FactoringLab.expect
    rw [Finset.sum_congr rfl (fun i hi => by rw [hg i hi] :
        ∀ i ∈ Ω, t.eval i * bandMean Ω n Y i = g (n i) * bandMean Ω n Y i),
      Finset.sum_congr rfl (fun i hi => hg i hi : ∀ i ∈ Ω, t.eval i = g (n i))]
  rw [hL, hR, cov_eq_cov_bandMean Ω n Y g]
