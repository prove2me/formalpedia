-- Prove2me | Theorems.hex_e3.hex_fb.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_ergodic
-- name    : CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:42:00.624146+00:00
-- url     : https://prove2.me/theorems/e3fb807b-08ba-5742-a5ca-bbf0d132e6ef
-- title:
--   Ergodic rate for multi-pollutant pricing with pollutant-specific step sizes
-- statement:
--   **Ergodic rate for multi-pollutant trial-and-error pricing with pollutant-specific step sizes.**
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. For every price vector $l\ge0$ fix an equilibrium $x(l)\in\mathrm{WE}(\tau+\sum_jl_jg_j)$. Let $(\lambda^*,x^*)$ be a market equilibrium: $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$, $\lambda^*\ge0$, $G_j(x^*)\le B_j$ and $\lambda^*_j(B_j-G_j(x^*))=0$.
--
--   Each pollutant has its own step size $\alpha_j>0$. From any $\lambda_0\ge0$, run
--   $$\lambda_{k+1,j}=\max\Big(0,\ \lambda_{k,j}+\alpha_j\big(G_j(x(\lambda_k))-B_j\big)\Big),\qquad \sum_j\alpha_j\|g_j\|^2\le2\mu .$$
--   Let $c=2\mu-\sum_j\alpha_j\|g_j\|^2\ge0$, and measure price errors in the weighted norm $\|v\|_\alpha^2=\sum_jv_j^2/\alpha_j$. For $n\ge1$ let
--   $$\bar x_n=\frac1n\sum_{k=0}^{n-1}x(\lambda_k)$$
--   be the time-averaged flow. Then:
--
--   1. $n\,c\,\|\bar x_n-x^*\|^2\le\|\lambda_0-\lambda^*\|_\alpha^2$;
--   2. for every pollutant $j$,
--   $$n\,c\,\big(\max\{0,\ G_j(\bar x_n)-B_j\}\big)^2\le\|g_j\|^2\,\|\lambda_0-\lambda^*\|_\alpha^2 .$$
--
--   When $\sum_j\alpha_j\|g_j\|^2<2\mu$, the averaged flow is therefore within $O(1/\sqrt n)$ of the market-equilibrium flow, and the average emissions exceed each budget by at most $O(1/\sqrt n)$. With a common step $\alpha_j=\alpha$ this is the common-step ergodic bound multiplied by $1/\alpha$.
--
--   **Formalization Note** The averaged flow is taken coordinatewise. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Time-averaged flows of multi-pollutant trial-and-error pricing with steps α_j satisfy n c ‖x̄ₙ − x*‖² ≤ Σ_j (λ₀_j − λ*_j)²/α_j and a matching O(1/√n) bound on average budget excess, where c = 2μ − Σ_j α_j ‖g_j‖². -/
theorem section_7_multi_pollutant_trial_and_error_separate_steps_ergodic (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    let c := 2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / α j ∧
    ∀ j, (n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 / α j := by sorry

end CarbonPricingTraffic
