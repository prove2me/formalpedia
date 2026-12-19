-- Prove2me | Theorems.hex_fb.hex_6d.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_price_volatility
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_price_volatility
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:24:32.55722+00:00
-- url     : https://prove2.me/theorems/fb6d19b1-e9c7-5b5c-a3f9-5d2d3b78a15c
-- title:
--   Noisy corridor price volatility: ‖λ_{k+1} − λ_k‖_w ≤ (1 + q) q^k ‖λ_0 − λ*‖_w + 2αV/(1 − q)
-- statement:
--   **Corridor pricing with noisy measurements: price changes decay geometrically down to a noise floor proportional to the measurement error.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Fix a target corridor $[\ell_j,h_j]$ with $0\le\ell_j$, and let $\lambda^*$ be a corridor equilibrium for it, with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator observes emissions with bounded errors: in period $k$ it observes $o_{k,j}$ with $\bigl(\sum_jw_j(o_{k,j}-G_j(x(\lambda^k)))^2\bigr)^{1/2}\le V$ for all $k$. Starting from $\lambda^0\ge0$, the regulator runs
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(o_{k,j}-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 .$$
--   Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\kappa>0$, $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$ and $E=\alpha V/(1-q)$. Then:
--
--   1. (price changes) for every $k$,
--   $$\|\lambda^{k+1}-\lambda^k\|_w\le(1+q)\,q^k\,\|\lambda^0-\lambda^*\|_w+2E ;$$
--   2. (total price movement) for every $n$,
--   $$\sum_{k=0}^{n-1}\|\lambda^{k+1}-\lambda^k\|_w\le\frac{1+q}{1-q}\,\|\lambda^0-\lambda^*\|_w+2nE .$$
--
--   Measurement noise keeps the prices moving: the price changes decay geometrically until they reach a noise floor of size at most $2E$, proportional to the error level $V$. The transient contribution to the total movement remains bounded independently of the horizon, while the noise contributes at most $2E$ per period.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. Weighted norms are written as `Real.sqrt` of weighted sums of squares.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Under the hypotheses of the noisy weighted corridor linear rate with κ > 0, q = √(1 − α κ) and E = α V / (1 − q): ‖λ_{k+1} − λ_k‖_w ≤ (1 + q) q^k ‖λ_0 − λ*‖_w + 2E for every k, and Σ_{k<n} ‖λ_{k+1} − λ_k‖_w ≤ (1 + q)/(1 − q) ‖λ_0 − λ*‖_w + 2nE for every n. -/
theorem section_7_price_corridor_noisy_separate_steps_price_volatility (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) * Real.sqrt (1 - α * κ) ^ k * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        2 * (α * V / (1 - Real.sqrt (1 - α * κ)))) ∧
    (∀ n, ∑ k ∈ Finset.range n, Real.sqrt (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) ≤
      (1 + Real.sqrt (1 - α * κ)) / (1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        n * (2 * (α * V / (1 - Real.sqrt (1 - α * κ))))) := by sorry

end CarbonPricingTraffic
