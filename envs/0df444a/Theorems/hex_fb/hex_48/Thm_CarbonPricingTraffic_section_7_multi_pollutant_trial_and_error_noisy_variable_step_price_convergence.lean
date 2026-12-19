-- Prove2me | Theorems.hex_fb.hex_48.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_variable_step_price_convergence
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_step_price_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:43:43.529467+00:00
-- url     : https://prove2.me/theorems/fb48c2c9-cb0b-5390-84f3-5f22355bb02a
-- title:
--   Noisy variable-step pricing: convergence of the credit prices
-- statement:
--   This result shows that multi-pollutant trial-and-error pricing still converges to market-clearing credit prices when emissions are measured with errors and the step sizes vary. The errors must be bounded, and their step-weighted sum must be finite.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Write $C=\sum_j\|g_j\|^2$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of the true levels $G(x(\lambda^k))$. Write $\nu_k=\|o^k-G(x(\lambda^k))\|$. Start from $\lambda^0\ge0$, choose steps $\alpha_k>0$ with $\alpha_kC\le\mu$, and update
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha_k(o^k_j-B_j)\bigr\}.$$
--   Assume that:
--
--   1. the errors are bounded, $\nu_k\le V$ for all $k$;
--   2. the step-weighted errors have bounded partial sums, $\sum_{k<n}\alpha_k\nu_k\le S$ for all $n$;
--   3. the steps are not summable, $\sum_k\alpha_k=\infty$.
--
--   Then there is a price vector $\bar\lambda$ such that
--   $$\lambda^k\longrightarrow\bar\lambda\qquad(k\to\infty),$$
--   and $(\bar\lambda,x^*)$ is again a market equilibrium: $\bar\lambda\ge0$, $x^*\in\mathrm{WE}(\tau+\sum_j\bar\lambda_jg_j)$, and $\bar\lambda_j(B_j-G_j(x^*))=0$ for all $j$.
--
--   So the noisy price process settles at market-clearing prices that implement the same traffic pattern $x^*$. The limit may differ from $\lambda^*$ when market-clearing prices are not unique.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. Non-summability is `¬ Summable α`, and convergence of prices is in the product topology on $\mathbb R^J$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant projected pricing with variable steps `α_k C ≤ μ`, `Σ α_k = ∞`, bounded errors `ν_k ≤ V` and `Σ_{k<n} α_k ν_k ≤ S`: the prices `λ_k` converge to a market-equilibrium price vector `λ̄` for the flow `x*`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_variable_step_price_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * (obs k j - B j)))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, 0 ≤ lb j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lb j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by sorry

end CarbonPricingTraffic
