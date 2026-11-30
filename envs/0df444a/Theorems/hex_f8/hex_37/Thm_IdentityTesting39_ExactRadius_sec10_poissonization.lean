-- Prove2me | Theorems.hex_f8.hex_37.Thm_IdentityTesting39_ExactRadius_sec10_poissonization
-- name    : IdentityTesting39.ExactRadius.sec10_poissonization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:35:53.750896+00:00
-- url     : https://prove2.me/theorems/f837f3de-eb17-4b3e-832b-e3670fcc6378
-- title:
--   Simulating a fixed-sample test from independent Poisson counts
-- statement:
--   Let $\iota$ be a finite label set, $M\in\mathbb N$, and let $F:\iota^M\to[0,1]$ be the rejection-probability function of a randomized test that uses $M$ ordered observations.
--
--   There is a function $G:\mathbb N^{\iota}\to[0,1]$ of a count vector, depending only on $F$, such that for every $n\ge0$ and every probability vector $p$ on $\iota$, if $X=(X_i)_{i\in\iota}$ has independent coordinates $X_i\sim\operatorname{Poi}(np_i)$, then
--
--   $$\mathbb E\,G(X)=\Pr\bigl(\operatorname{Poi}(n)\ge M\bigr)\cdot\mathbb E_{x\sim p^{\otimes M}}F(x).$$
--
--   Thus a fixed-sample test is simulated on the Poisson experiment by using $M$ of the observations whenever at least $M$ are available and rejecting nowhere otherwise; the expected rejection is the fixed-sample one, discounted only by the probability of count underflow. This is the Poissonization step that converts Poisson-mixture lower bounds into fixed-sample lower bounds.
--
--   **Formalization Note** The Poisson experiment is `poissonExperiment n p`, the product of `poissonMeasure (toNNReal (n p_i))`; the fixed-sample expectation is the finite sum `sampleExpectation p M F`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §10 (printed pp.13–14, PDF pp.14–15): 'A fixed-m tester ... would induce a Poisson tester using the first m observations whenever available' and 'Simulating the Bm samples from Poi(n)'

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §10, printed pp.13–14 / PDF pp.14–15: simulating a fixed-sample test from Poisson counts. -/
theorem sec10_poissonization {ι : Type} [Fintype ι] (M : ℕ) (F : (Fin M → ι) → ℝ)
    (hF : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ G : (ι → ℕ) → ℝ, (∀ X, G X ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ (n : ℝ) (p : ι → ℝ), 0 ≤ n → ProbabilityVector p →
        ∫ X, G X ∂poissonExperiment n p =
          (poissonMeasure (Real.toNNReal n) {k | M ≤ k}).toReal * sampleExpectation p M F := by sorry

end IdentityTesting39.ExactRadius
