-- Prove2me | Theorems.hex_ec.hex_e1.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_cocoercive_linear_rate
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_cocoercive_linear_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:37:13.530482+00:00
-- url     : https://prove2.me/theorems/ece13a90-ff1c-51a3-be77-ca5158e9cf28
-- title:
--   Weighted multi-pollutant pricing: linear rate under $\alpha C_w \le \mu$
-- statement:
--   **Linear convergence rate of multi-pollutant trial-and-error pricing with pollutant-specific step weights, under the $\kappa$-free step condition $\alpha C_w\le\mu$.**
--
--   Consider a traffic network with path flows $x$, a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$), and $J$ pollutants. Pollutant $j$ is emitted at constant rate $g_{j,p}$ on path $p$, so the total emission is $G_j(x)=\sum_{i,p} g_{j,p}\,x_{i,p}$, and its cap is $B_j$. For a price vector $\lambda\ge 0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Let $\lambda^*\ge 0$ be an equilibrium price with equilibrium flow $x^*$: emissions satisfy the caps, $G_j(x^*)\le B_j$, with complementary slackness $\lambda^*_j\,(B_j-G_j(x^*))=0$.
--
--   Fix pollutant weights $w_j>0$ and a step size $\alpha>0$. Starting from $\lambda^0\ge 0$, the prices are updated by the projected trial-and-error rule
--   $$\lambda^{k+1}_j=\max\bigl\{0,\ \lambda^k_j+\alpha\,w_j\,\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}.$$
--   Measure distances in the weighted norm $\|\lambda\|_w^2=\sum_j \lambda_j^2/w_j$, and set $C_w=\sum_j w_j\sum_{i,p} g_{j,p}^2$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for every $\lambda\ge 0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\,\|\lambda-\lambda^*\|_w^2;$$
--   2. $\alpha\kappa\le 1$;
--   3. $\alpha\,C_w\le\mu$.
--
--   Then the iterates converge linearly: for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w^2\le(1-\alpha\kappa)^n\,\|\lambda^0-\lambda^*\|_w^2 .$$
--
--   With all weights equal to $1$, this is the co-coercive linear rate for the multi-pollutant price adjustment of Section 7. Compared with the earlier weighted linear rate, the step condition $\alpha C_w^2\le\kappa\mu^2$ is replaced by the weaker condition $\alpha C_w\le\mu$, which does not involve the response modulus $\kappa$. The weights let a regulator use a different adjustment speed for each pollutant while keeping a geometric convergence guarantee.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The strong-monotonicity estimate for the equilibrium flow map comes from the platform's Lemma 4.1 (`lemma_4_1_strongly_monotone_lipschitz`).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Multi-pollutant trial-and-error pricing with pollutant-specific step weights `w` converges linearly in the weighted norm, `‖λⁿ - λ*‖²_w ≤ (1 - ακ)ⁿ ‖λ⁰ - λ*‖²_w`, under the step condition `α C_w ≤ μ`. -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_cocoercive_linear_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤ (1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
