-- Prove2me | Theorems.hex_ef.hex_d7.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_cocoercive_linear_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_cocoercive_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:33:49.32728+00:00
-- url     : https://prove2.me/theorems/efd7e145-1a94-5e14-bfba-ff0fbb4e59df
-- title:
--   Noisy multi-pollutant pricing: linear rate under $\alpha C \le \mu$
-- statement:
--   This result shows that, under a strong emission response and the step-size condition $\alpha C\le\mu$, multi-pollutant trial-and-error pricing with bounded measurement errors converges geometrically fast to a neighbourhood of the market-clearing prices. The radius of the neighbourhood is proportional to the error bound.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   Assume the emission response is strongly monotone with modulus $\kappa$: $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$ for all $\lambda\ge0$.
--
--   In round $k$ the regulator observes $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$, with $\|o^k-G(x(\lambda^k))\|\le V$. It updates
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha(o^k_j-B_j)\bigr\},$$
--   where $\alpha>0$, $\alpha\kappa\le1$ and $\alpha C\le\mu$. Let $q=\sqrt{1-\alpha\kappa}$. Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|\ \le\ q^n\,\|\lambda^0-\lambda^*\|+\alpha V\sum_{i<n}q^i .$$
--
--   In particular, if $\alpha\kappa>0$, then $\limsup_n\|\lambda^n-\lambda^*\|\le\alpha V/(1-q)$. Measurement errors thus cause only a proportional steady-state bias, not divergence.
--
--   Compared with the earlier noisy linear rate, the step condition $\alpha C^2\le\kappa\mu^2$ is replaced by the weaker, $\kappa$-free condition $\alpha C\le\mu$.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With observation errors bounded by `V`, multi-pollutant trial-and-error pricing satisfies `‖λⁿ - λ*‖ ≤ qⁿ ‖λ⁰ - λ*‖ + αV ∑_{i<n} qⁱ` with `q = √(1 - ακ)`, under the step condition `α C ≤ μ`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_cocoercive_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
        α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ i := by sorry

end CarbonPricingTraffic
