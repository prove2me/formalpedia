-- Prove2me | Theorems.hex_f2.hex_2c.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_ergodic_lagrangian_gap
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_ergodic_lagrangian_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:58:08.86322+00:00
-- url     : https://prove2.me/theorems/f22cc0fc-7634-5b51-9f33-876efbd87937
-- title:
--   Weighted corridor pricing: Lagrangian gap of the averaged flow
-- statement:
--   This result gives a primal-recovery guarantee for trial-and-error pricing with a price corridor (Section 7) and pollutant-specific step sizes. It is measured by the Lagrangian of the corridor equilibrium price and needs no strong monotonicity and no step-size condition.
--
--   Let $\Phi$ be a convex potential of the cost map $\tau$ on the set $F$ of feasible flows. There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$. Each pollutant has a step weight $w_j>0$, and $\|v\|_{w^{-1}}^2=\sum_jv_j^2/w_j$. For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Run the corridor-clamped update with any constant step $\alpha>0$ from any $\lambda^0$ in the corridor,
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},$$
--   and write
--   $$\mathcal L(y)=\Phi(y)+\sum_j\lambda^*_j\bigl(G_j(y)-G_j(x^*)\bigr)$$
--   for the Lagrangian at the equilibrium price, normalized so that $\mathcal L(x^*)=\Phi(x^*)$. Then:
--
--   1. every iterate satisfies $\mathcal L(x(\lambda^k))\ge\Phi(x^*)$;
--   2. for every $n\ge1$, the averaged flow $\bar x^n=\frac1n\sum_{k=0}^{n-1}x(\lambda^k)$ satisfies
--   $$n\,\bigl(\mathcal L(\bar x^n)-\Phi(x^*)\bigr)\ \le\ \frac{\|\lambda^0-\lambda^*\|_{w^{-1}}^2}{2\alpha}+\frac\alpha2\sum_{k=0}^{n-1}\sum_jw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)^2 .$$
--
--   The Lagrangian charges the equilibrium price $\lambda^*_j$ for every unit of emissions above the equilibrium level $G_j(x^*)$. With bounded weighted excess emissions $\sum_jw_j(G_j(x(\lambda^k))-B_j)^2\le M$, the bound reads $\|\lambda^0-\lambda^*\|_{w^{-1}}^2/(2\alpha n)+\alpha M/2$, the classical subgradient primal-recovery rate. In the orthant case, complementary slackness turns $\mathcal L$ into the usual Lagrangian $\Phi+\langle\lambda^*,G-B\rangle$.
--
--   **Formalization Note.** Norms are Euclidean, written as sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`. The equilibrium selection $x(\cdot)$ is an arbitrary function with $x(\lambda)\in\mathrm{WE}(\lambda)$ for all $\lambda\ge0$. The averaged flow is written coordinatewise as `(∑ k ∈ Finset.range n, xs (lam k) ip) / n`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- Primal recovery for corridor-clamped trial-and-error pricing with steps `α w_j`: with `𝓛(y) = Φ(y) + λ*·(G(y) − G(x*))` at a corridor equilibrium `(λ*, x*)`, every iterate has `𝓛(x(λᵏ)) ≥ Φ(x*)`, and for every `α > 0`, `w_j > 0` and `n ≥ 1` the averaged flow satisfies `n (𝓛(x̄ⁿ) − Φ(x*)) ≤ (∑_j (λ⁰_j − λ*_j)² / w_j) / (2α) + (α/2) ∑_{k<n} ∑_j w_j (G_j(x(λᵏ)) − B_j)²` (Griesbach et al., arXiv:2508.09280v2: Proposition 4.1, p. 18; Remark 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_separate_steps_ergodic_lagrangian_gap (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (α : ℝ) (hα : 0 < α)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, Φ xstar ≤ Φ (xs (lam k)) + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) -
      Inst.totalExt (Inst.constExt g) j xstar)) ∧
    ∀ n : ℕ, 0 < n →
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
      (n : ℝ) * (Φ xbar + ∑ j, ls j * (Inst.totalExt (Inst.constExt g) j xbar -
        Inst.totalExt (Inst.constExt g) j xstar) - Φ xstar) ≤
        (∑ j, (lam 0 j - ls j) ^ 2 / w j) / (2 * α) +
          α / 2 * ∑ k ∈ Finset.range n, ∑ j,
            w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ^ 2 := by sorry

end CarbonPricingTraffic
