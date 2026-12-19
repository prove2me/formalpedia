-- Prove2me | Theorems.hex_f4.hex_cd.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_cocoercive_extended_step_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_cocoercive_extended_step_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:47:57.605538+00:00
-- url     : https://prove2.me/theorems/f4cd3d18-6089-526f-a95b-8df8b2dc431e
-- title:
--   Noisy multi-pollutant pricing: linear rate for steps $\alpha C \le 2\mu$
-- statement:
--   This result shows that, under a strong emission response and any step size with $\alpha C\le2\mu$, multi-pollutant trial-and-error pricing with bounded measurement errors converges geometrically fast to a neighbourhood of the market-clearing prices. The radius of the neighbourhood is proportional to the error bound.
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
--   where $\alpha>0$, $\alpha C\le2\mu$ and $\rho:=\alpha\kappa(2-\alpha C/\mu)\le1$. Let $q=\sqrt{1-\rho}$. Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|\ \le\ q^n\,\|\lambda^0-\lambda^*\|+\alpha V\sum_{i<n}q^i .$$
--
--   In particular, if $\rho>0$, then $\limsup_n\|\lambda^n-\lambda^*\|\le\alpha V/(1-q)$. Measurement errors thus cause only a proportional steady-state bias, not divergence.
--
--   This extends the step range from $\alpha C\le\mu$ to $\alpha C\le2\mu$; for $\kappa\ge0$ and $\alpha C\le\mu$ the factor $q$ is at most $\sqrt{1-\alpha\kappa}$.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- With observation errors bounded by `V` and any step `α` with `α C ≤ 2μ`, multi-pollutant trial-and-error pricing satisfies `‖λⁿ - λ*‖ ≤ qⁿ ‖λ⁰ - λ*‖ + αV ∑_{i<n} qⁱ` with `q = √(1 - ρ)`, `ρ = ακ(2 - αC/μ) ≤ 1`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_cocoercive_extended_step_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤
      Real.sqrt (1 - α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ)) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
        α * V * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ * (2 - α * (∑ j, ∑ ip, g j ip ^ 2) / μ)) ^ i := by sorry

end CarbonPricingTraffic
