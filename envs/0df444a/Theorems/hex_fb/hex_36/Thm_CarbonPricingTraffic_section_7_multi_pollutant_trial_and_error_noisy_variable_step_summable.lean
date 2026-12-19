-- Prove2me | Theorems.hex_fb.hex_36.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_variable_step_summable
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_step_summable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:34:58.910555+00:00
-- url     : https://prove2.me/theorems/fb36e384-8f39-504e-b799-6f3714479ea9
-- title:
--   Noisy variable-step pricing: summability of the step-weighted flow error
-- statement:
--   This result shows that, under noisy emission measurements and variable step sizes, multi-pollutant trial-and-error pricing still makes the step-weighted squared flow error summable, provided the step-weighted observation errors are summable.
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
--   Assume that $\sum_{k<n}\alpha_k\nu_k\le S$ for every $n$. Then, for every $n$,
--   $$\mu\sum_{k<n}\alpha_k\,\|x(\lambda^k)-x^*\|^2\ \le\ \bigl(\|\lambda^0-\lambda^*\|+S\bigr)^2+2S^2 .$$
--
--   So $\sum_k\alpha_k\|x(\lambda^k)-x^*\|^2<\infty$. If moreover $\sum_k\alpha_k=\infty$, the flow error must become arbitrarily small along a subsequence. This is the noisy counterpart of the summability estimate for exact measurements, where the bound is $\|\lambda^0-\lambda^*\|^2$.
--
--   **Formalization Note.** Norms are Euclidean, written as square roots of sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Noisy multi-pollutant projected pricing with variable steps `α_k C ≤ μ`: if `Σ_{k<n} α_k ν_k ≤ S` for all `n`, then `μ Σ_{k<n} α_k ‖x(λ_k) − x*‖² ≤ (‖λ₀ − λ*‖ + S)² + 2S²`. -/
theorem section_7_multi_pollutant_trial_and_error_noisy_variable_step_summable (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) ^ 2 + 2 * S ^ 2 := by sorry

end CarbonPricingTraffic
