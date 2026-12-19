-- Prove2me | Theorems.hex_fa.hex_f0.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_stopping_rule
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_stopping_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:29:03.663278+00:00
-- url     : https://prove2.me/theorems/faf0a295-0f3d-53a9-8ad3-9088abd14851
-- title:
--   Multi-pollutant pricing: a correct and terminating stopping rule
-- statement:
--   **Multi-pollutant trial-and-error pricing: a correct and terminating stopping rule.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge0$ be an equilibrium price with flow $x^*$, so that $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$. Write $C=\sum_j\|g_j\|^2$.
--
--   Starting from $\lambda^0\ge0$, run the projected trial-and-error update
--   $$\lambda^{k+1}_j=\max\{0,\ \lambda^k_j+\alpha(G_j(x(\lambda^k))-B_j)\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ with $\kappa>0$: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}\in[0,1)$ and fix a tolerance $\varepsilon>0$. Consider the stopping rule
--   $$\text{stop at the first }n\text{ with }\|\lambda^n-\lambda^{n+1}\|\le(1-q)\,\varepsilon .$$
--   Then:
--
--   1. **(correctness)** whenever $\|\lambda^n-\lambda^{n+1}\|\le(1-q)\varepsilon$, we have $\|\lambda^n-\lambda^*\|\le\varepsilon$;
--   2. **(termination)** some $n$ satisfies $\|\lambda^n-\lambda^{n+1}\|\le(1-q)\varepsilon$.
--
--   The rule uses only the observed price updates and the known constants $\alpha$ and $\kappa$. It therefore gives the regulator a practical way to decide when the trial-and-error process of Section 7 has located the equilibrium price to a prescribed accuracy.
--
--   **Formalization Note** Norms are Euclidean, written as square roots of sums of squares. Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Stopping rule for multi-pollutant trial-and-error pricing: under the hypotheses of the linear rate with `κ > 0` and `q = √(1 − α κ)`, for every `ε > 0`, (1) `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε` implies `‖λ_n − λ*‖ ≤ ε`, and (2) some `n` satisfies `‖λ_n − λ_{n+1}‖ ≤ (1 − q) ε`. -/
theorem section_7_multi_pollutant_trial_and_error_stopping_rule (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ ε > 0,
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ (1 - Real.sqrt (1 - α * κ)) * ε →
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ ε) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ (1 - Real.sqrt (1 - α * κ)) * ε) := by sorry

end CarbonPricingTraffic
