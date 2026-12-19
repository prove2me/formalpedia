-- Prove2me | Theorems.hex_e6.hex_6c.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale
-- name    : CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:12.557327+00:00
-- url     : https://prove2.me/theorems/e66c7621-5a03-54db-912d-a5b1bd7cfde6
-- title:
--   Price corridor, noisy pricing with separate step weights and variable scale: weighted noise accumulation bound
-- statement:
--   This result shows that corridor-clamped trial-and-error pricing (Section 7) with a separate step weight for each credit market and a variable common step scale stays stable when emissions are measured with errors. Price errors measured in the natural weighted norm grow by at most the accumulated weighted observation errors.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\underline\lambda_j,\overline\lambda_j]$ with $\underline\lambda_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\underline\lambda_j\le\lambda^*_j\le\overline\lambda_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\underline\lambda_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<\overline\lambda_j$ then $G_j(x^*)\le B_j$.
--
--   Fix weights $w_j>0$ and scales $\eta_k>0$ with $\eta_k\sum_jw_j\|g_j\|^2\le\mu$. In round $k$ the regulator observes emission levels $o^k\in\mathbb R^J$ instead of $G(x(\lambda^k))$, and updates from any $\lambda^0\ge0$
--   $$\lambda^{k+1}_j=\min\Bigl\{\overline\lambda_j,\ \max\bigl\{\underline\lambda_j,\ \lambda^k_j+\eta_kw_j\,(o^k_j-B_j)\bigr\}\Bigr\}.$$
--   Write $\|v\|_{w}=\bigl(\sum_jv_j^2/w_j\bigr)^{1/2}$, and define the weighted observation error
--   $$\nu_k=\Bigl(\sum_jw_j\bigl(o^k_j-G_j(x(\lambda^k))\bigr)^2\Bigr)^{1/2}.$$
--   Then, for every $n$,
--   $$\|\lambda^n-\lambda^*\|_{w}\ \le\ \|\lambda^0-\lambda^*\|_{w}+\sum_{k<n}\eta_k\,\nu_k .$$
--
--   In particular the price error stays bounded whenever $\sum_k\eta_k\nu_k<\infty$. This is the corridor counterpart of the weighted noisy accumulation bound for the projected update.
--
--   **Formalization Note.** The scale is the Lean variable `α`, and the step for pollutant $j$ in round $k$ is `α k * w j`. The observations are an arbitrary sequence `obs`. Norms are written as square roots of weighted sums of squares. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped trial-and-error pricing with step weights `w_j > 0`, a variable scale `α_k > 0` with `α_k ∑_j w_j ‖g_j‖² ≤ μ`, and noisy observations `obs`: for every `n`, `‖λⁿ − λ*‖_w ≤ ‖λ⁰ − λ*‖_w + ∑_{k<n} α_k ν_k`, where `‖v‖_w² = ∑_j v_j² / w_j` and `ν_k = (∑_j w_j (obs_kj − G_j(x(λᵏ)))²)^{1/2}` (Griesbach et al., arXiv:2508.09280v2: Lemma 4.1, p. 25; Section 7, p. 40). -/
theorem section_7_price_corridor_noisy_separate_steps_variable_scale (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j)))) :
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
      ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) := by sorry

end CarbonPricingTraffic
