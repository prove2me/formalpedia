-- Prove2me | Theorems.hex_e9.hex_a2.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_delayed_measurement
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_delayed_measurement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:55:13.583806+00:00
-- url     : https://prove2.me/theorems/e9a235f1-d738-5167-804b-043df50e2bb0
-- title:
--   Corridor pricing with a one-period measurement delay converges at the linear rate ρ, the root of ρ² = (q + β)ρ + β
-- statement:
--   **Corridor trial-and-error pricing with a one-period measurement delay still converges at a linear rate, provided the step is small relative to the strong monotonicity of the travel times.**
--
--   Consider a traffic network with a $\mu$-strongly monotone latency map $\tau$ ($\mu>0$) and $J$ pollutants with constant emission factors $g_j$. Total emissions are $G_j(x)=\sum_{i,p}g_{j,p}x_{i,p}$ and caps are $B_j$. For $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium of the priced game. Each price is confined to a corridor $[\ell_j,h_j]$ with $0\le\ell_j$. Let $\lambda^*$ be a corridor equilibrium with flow $x^*$: $\ell_j\le\lambda^*_j\le h_j$, $G_j(x^*)\ge B_j$ whenever $\lambda^*_j>\ell_j$, and $G_j(x^*)\le B_j$ whenever $\lambda^*_j<h_j$. Each pollutant has a step weight $w_j>0$. Write $C_w=\sum_jw_j\|g_j\|^2$ and $\|v\|_w=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$.
--
--   The regulator only learns the emissions of a period after the next prices are set, so it updates with the emissions of the previous period. Starting from $\lambda^0\ge0$,
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\alpha w_j\bigl(G_j(x(\lambda^{k-1}))-B_j\bigr)\bigr\}\Bigr\},\qquad\alpha>0 ,$$
--   with the convention $\lambda^{-1}=\lambda^0$. Assume:
--
--   1. the emission response is $\kappa$-strongly monotone around $\lambda^*$ in the weighted norm: for all $\lambda\ge0$, $\sum_j(\lambda_j-\lambda^*_j)(G_j(x(\lambda))-G_j(x^*))\le-\kappa\|\lambda-\lambda^*\|_w^2$;
--   2. $\alpha\kappa\le1$ and $\alpha C_w^2\le\kappa\mu^2$.
--
--   Let $q=\sqrt{1-\alpha\kappa}$, $\beta=\alpha C_w/\mu$, and let
--   $$\rho=\frac{q+\beta+\sqrt{(q+\beta)^2+4\beta}}{2}$$
--   be the larger root of $\rho^2=(q+\beta)\rho+\beta$. Then:
--
--   1. for every $n$, $\|\lambda^n-\lambda^*\|_w\le\rho^n\,\|\lambda^0-\lambda^*\|_w$;
--   2. if $q+2\beta<1$, then $\rho<1$ and $\|\lambda^n-\lambda^*\|_w\to0$ at the linear rate $\rho$.
--
--   Emission data typically become available only with a lag. The result quantifies how much of the contraction of the undelayed rule survives: the delay acts as a measurement error proportional to the latest price change, and the rate degrades from $q$ to $\rho$. The condition $q+2\beta<1$ asks that the contraction gained per step, $1-q$, exceed twice the delay penalty $\beta$.
--
--   **Formalization Note** Wardrop equilibria are taken in the sense of the shared model definition `Inst.WE` with constant emission rates `Inst.constExt g`. The delayed index is the natural-number subtraction `k - 1`, so the first update uses the emissions at $\lambda^0$. The quantities $q$, $\beta$ and $\rho$ are passed as parameters together with their defining equations.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules; dynamic settings as next steps); Section 1, p. 3 (ETS-II for road transport); Lemma 4.1, p. 25; Section 5.3, pp. 33-34 (market equilibria of emission-credit markets)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Delayed corridor pricing λ_{k+1,j} = min(hi_j, max(lo_j, λ_kj + α w_j (G_j(x(λ_{k−1})) − B_j))) under the hypotheses of the weighted corridor linear rate: with q = √(1 − α κ), β = α C_w / μ and ρ = (q + β + √((q + β)² + 4β)) / 2, ‖λ_n − λ*‖_w ≤ ρ^n ‖λ_0 − λ*‖_w; if q + 2β < 1 then ρ < 1 and ‖λ_n − λ*‖_w → 0. -/
theorem section_7_price_corridor_separate_steps_delayed_measurement (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - 1))) - B j))))
    (q β ρ : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ)
    (hρ : ρ = (q + β + Real.sqrt ((q + β) ^ 2 + 4 * β)) / 2) :
    (∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j)) ∧
    (q + 2 * β < 1 → ρ < 1 ∧
      Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0)) := by sorry

end CarbonPricingTraffic
