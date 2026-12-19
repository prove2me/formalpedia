-- Prove2me | Theorems.hex_f3.hex_b7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_price_error_certificate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_price_error_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:05:30.162248+00:00
-- url     : https://prove2.me/theorems/f3b77b45-5816-5cb1-b8ac-4630cb9d7217
-- title:
--   Multi-pollutant pricing: a computable certificate for the price error
-- statement:
--   **A computable certificate for the price error of multi-pollutant pricing when all caps bind.**
--
--   Consider a traffic network with $J$ pollutants with constant emission factors $g_j$, total emissions $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$, and caps $B_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be the traffic flow induced by $\lambda$. Let $\lambda^*$ be an equilibrium price with flow $x^*$ satisfying complementary slackness
--   $$\lambda^*_j\bigl(B_j-G_j(x^*)\bigr)=0\qquad\text{for all }j,$$
--   and suppose that every cap binds in the sense that $\lambda^*_j>0$ for all $j$. Assume the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\,\|\lambda-\lambda^*\|^2 .$$
--   Then for every price vector $\lambda\ge0$,
--   $$\kappa\,\|\lambda-\lambda^*\|\ \le\ \bigl\|G(x(\lambda))-B\bigr\| .$$
--
--   The right-hand side involves only the observed emissions at the current price and the known caps. It therefore gives an a-posteriori certificate for how far a trial price is from the equilibrium price, which can serve as a stopping rule for the trial-and-error schemes of Section 7. For example, it guarantees $\|\lambda-\lambda^*\|\le\varepsilon$ once $\|G(x(\lambda))-B\|\le\kappa\varepsilon$.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The map $\lambda\mapsto x(\lambda)$ is an arbitrary function `xs`; all the needed information about it is contained in the strong-monotonicity hypothesis.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- A-posteriori price-error certificate: if every equilibrium price is positive (all caps bind) and the emission response is `κ`-strongly monotone around `λ*`, then `κ ‖λ − λ*‖ ≤ ‖G(x(λ)) − B‖` for every `λ ≥ 0`. -/
theorem section_7_multi_pollutant_price_error_certificate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (ls : J → ℝ) (hpos : ∀ j, 0 < ls j) (xstar : N.Flow)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (l : J → ℝ) (hl : ∀ j, 0 ≤ l j) :
    κ * Real.sqrt (∑ j, (l j - ls j) ^ 2) ≤
      Real.sqrt (∑ j, (Inst.totalExt (Inst.constExt g) j (xs l) - B j) ^ 2) := by sorry

end CarbonPricingTraffic
