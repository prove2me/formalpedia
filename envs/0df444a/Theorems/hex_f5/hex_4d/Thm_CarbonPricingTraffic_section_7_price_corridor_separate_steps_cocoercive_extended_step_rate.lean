-- Prove2me | Theorems.hex_f5.hex_4d.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_cocoercive_extended_step_rate
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_cocoercive_extended_step_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:45:20.209517+00:00
-- url     : https://prove2.me/theorems/f54d59c1-3e2b-5b76-9040-de3daea05b9f
-- title:
--   Weighted corridor pricing: linear rate for steps $\alpha C_w \le 2\mu$
-- statement:
--   **Linear convergence rate of corridor-clamped pricing with pollutant-specific step weights, for every step with $\alpha C_w\le2\mu$.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_p g_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$ with $\ell_j\ge 0$. For each price vector $\lambda\ge 0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell\le\lambda^*\le h$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$;
--   3. $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$.
--
--   Fix pollutant weights $w_j>0$ and a step $\alpha>0$. Start from any $\lambda^0\ge 0$ and run the weighted clamped update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha\,w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Measure prices in the weighted norm $\|\lambda\|_w^2=\sum_j\lambda_j^2/w_j$, and write $C_w=\sum_j w_j\|g_j\|^2$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$: for all $\lambda\ge 0$,
--   $$\sum_j(\lambda_j-\lambda^*_j)\bigl(G_j(x(\lambda))-G_j(x^*)\bigr)\le-\kappa\|\lambda-\lambda^*\|_w^2;$$
--   2. $\alpha C_w\le2\mu$;
--   3. $\rho\le1$, where $\rho=\alpha\kappa\bigl(2-\alpha C_w/\mu\bigr)$.
--
--   Then for every $n$,
--   $$\|\lambda^n-\lambda^*\|_w^2\le(1-\rho)^n\,\|\lambda^0-\lambda^*\|_w^2 .$$
--
--   This extends the admissible step range of the weighted corridor scheme from $\alpha C_w\le\mu$ to $\alpha C_w\le2\mu$, the classical range for projected gradient methods with co-coercive operators. The best factor this bound gives, $1-\kappa\mu/C_w$, is attained at $\alpha=\mu/C_w$. With all weights equal to $1$ it reduces to the unweighted extended-step rate.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The strong-monotonicity estimate for equilibrium flows is the platform's Lemma 4.1 (`lemma_4_1_strongly_monotone_lipschitz`).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- For every step `α` with `α C_w ≤ 2μ`, weighted corridor-clamped trial-and-error pricing satisfies `‖λⁿ - λ*‖²_w ≤ (1 - ρ)ⁿ ‖λ⁰ - λ*‖²_w` with `ρ = ακ(2 - αC_w/μ)`, provided `ρ ≤ 1`. -/
theorem section_7_price_corridor_separate_steps_cocoercive_extended_step_rate (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α)
    (hακ : α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤
      (1 - α * κ * (2 - α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by sorry

end CarbonPricingTraffic
