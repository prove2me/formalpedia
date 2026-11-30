-- Prove2me | Theorems.hex_de.hex_07.Thm_MetricTSPSublinear_claim_9_11_expectation_step
-- name    : MetricTSPSublinear.claim_9_11_expectation_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:02:43.281389+00:00
-- url     : https://prove2.me/theorems/de0758a7-58a9-5117-8776-28f025589e6a
-- title:
--   Claim 9.11: $\mathbb E[\widehat\mu_H]\le\mathbb E[\mu(H)]+\varepsilon U^*/16$
-- statement:
--   The expectation step in the proof of **Claim 9.11** of Azarmehr–Behnezhad: "Since $\widehat\mu_H\le\mu(H)$ with high probability, and $\widehat\mu_H$ is truncated to $U^*/2$, letting the probability of failure be $\varepsilon/8$, it follows that
--   $$\mathbb E[\widehat\mu_H]\le\mathbb E[\mu(H)]+\varepsilon U^*/16."$$
--   This bound is used in the upper estimate $\mathbb E[Z]\le2\mu(G)+\varepsilon U^*/8$ of (15).
--
--   **Setting.** Let $(\Omega,\mathcal F,\mathbb P)$ be a probability space. Let $\widehat\mu_H$ and $\mu(H)$ be integrable random variables, and let $G\in\mathcal F$ be the success event of the matching-size estimator. Let $U^*\ge0$ and $\varepsilon$ be reals. Assume:
--
--   1. (truncation) $0\le\widehat\mu_H\le U^*/2$ everywhere;
--   2. $\mu(H)\ge0$ everywhere;
--   3. (success) $\widehat\mu_H\le\mu(H)$ on $G$;
--   4. (failure probability) $\mathbb P(G^{\mathrm c})\le\varepsilon/8$.
--
--   **Claim.**
--   $$\mathbb E[\widehat\mu_H]\ \le\ \mathbb E[\mu(H)]+\frac{\varepsilon U^*}{16}.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, proof of Claim 9.11, upper bound (p.41)

import Mathlib

namespace MetricTSPSublinear

theorem claim_9_11_expectation_step {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (muHat muH : Ω → ℝ) (Ustar ε : ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hint1 : MeasureTheory.Integrable muHat P) (hint2 : MeasureTheory.Integrable muH P)
    (hU : 0 ≤ Ustar) (htrunc : ∀ ω, 0 ≤ muHat ω ∧ muHat ω ≤ Ustar / 2) (hpos : ∀ ω, 0 ≤ muH ω)
    (hgood : ∀ ω ∈ G, muHat ω ≤ muH ω) (hfail : P.real Gᶜ ≤ ε / 8) :
    ∫ ω, muHat ω ∂P ≤ ∫ ω, muH ω ∂P + ε * Ustar / 16 := by sorry

end MetricTSPSublinear
