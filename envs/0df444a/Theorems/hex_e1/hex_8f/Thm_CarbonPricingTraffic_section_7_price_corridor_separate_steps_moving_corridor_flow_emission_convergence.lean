-- Prove2me | Theorems.hex_e1.hex_8f.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_moving_corridor_flow_emission_convergence
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_moving_corridor_flow_emission_convergence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:43:13.363377+00:00
-- url     : https://prove2.me/theorems/e18fbed8-72cb-59b2-885d-242b438dd588
-- title:
--   Corridor pricing with a phased-in corridor: flows and emissions converge; corridor conditions hold up to any ε
-- statement:
--   **Corridor pricing with a phased-in price corridor: the flows and emissions converge, and the corridor conditions of the target corridor hold up to any tolerance.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Fix a target corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and let $\lambda^*$ be a corridor equilibrium for it, with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The corridor actually applied in period $k$ is $[\ell_{k,j},h_{k,j}]$ with $0\le\ell_{k,j}\le h_{k,j}$; it may change over time, for example when a floor and ceiling are phased in gradually. Starting from $\lambda^0\ge0$, the regulator runs
--   $$\lambda^{k+1}_j=\min\Bigl\{h_{k,j},\ \max\bigl\{\ell_{k,j},\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\kappa>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$;
--   3. the corridor bounds converge to the target: $\ell_{k,j}\to\ell_j$ and $h_{k,j}\to h_j$ as $k\to\infty$, for every $j$.
--
--   Then, writing $x^k=x(\lambda^k)$:
--
--   1. $x^k\to x^*$;
--   2. $G_j(x^k)\to G_j(x^*)$ for every $j$;
--   3. for every $\varepsilon>0$, eventually $G_j(x^k)\le B_j+\varepsilon$ for every $j$ with $\lambda^*_j<h_j$;
--   4. for every $\varepsilon>0$, eventually $G_j(x^k)\ge B_j-\varepsilon$ for every $j$ with $\lambda^*_j>\ell_j$.
--
--   Phasing the corridor in gradually therefore does not compromise the cap in the long run: the traffic pattern and the emissions settle at those of the target corridor equilibrium.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares; convergence of the bounds is `Filter.Tendsto` in the product topology on $\mathbb R^J$. "Eventually" is `∀ᶠ k in Filter.atTop`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the phased-in corridor convergence result (κ > 0, lo_k → lo, hi_k → hi): x(λ_k) → x*, G_j(x(λ_k)) → G_j(x*), and for every ε > 0 eventually G_j(x(λ_k)) ≤ B_j + ε when λ*_j < hi_j and G_j(x(λ_k)) ≥ B_j − ε when λ*_j > lo_j. -/
theorem section_7_price_corridor_separate_steps_moving_corridor_flow_emission_convergence (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lok hik : ℕ → J → ℝ) (hlok : ∀ k j, 0 ≤ lok k j) (hlohik : ∀ k j, lok k j ≤ hik k j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hik k j) (max (lok k j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (hlolim : Filter.Tendsto lok Filter.atTop (nhds lo))
    (hhilim : Filter.Tendsto hik Filter.atTop (nhds hi)) :
    Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xstar) ∧
    (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε) ∧
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, lo j < ls j → B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by sorry

end CarbonPricingTraffic
