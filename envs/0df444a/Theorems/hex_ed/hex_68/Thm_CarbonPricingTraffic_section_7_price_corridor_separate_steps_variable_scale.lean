-- Prove2me | Theorems.hex_ed.hex_68.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_variable_scale
-- name    : CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:08:58.163553+00:00
-- url     : https://prove2.me/theorems/ed68c715-32c0-578b-bee9-8c067512d4b8
-- title:
--   Corridor pricing with separate step weights and a variable common scale
-- statement:
--   This result extends trial-and-error pricing inside a price corridor to a separate step weight for each credit market combined with a common step scale that varies from round to round. Price corridors are the price floors and ceilings of an emission trading system such as ETS-II.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$. Each pollutant has a price corridor $[\ell_j,h_j]$ with $\ell_j\ge0$.
--
--   For each price vector $\lambda\ge0$, let $x(\lambda)$ be a Wardrop equilibrium for the priced costs $\tau+\sum_j\lambda_jg_j$. Let $(\lambda^*,x^*)$ be a corridor equilibrium:
--
--   1. $\ell_j\le\lambda^*_j\le h_j$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. if $\lambda^*_j>\ell_j$ then $G_j(x^*)\ge B_j$;
--   3. if $\lambda^*_j<h_j$ then $G_j(x^*)\le B_j$.
--
--   Fix weights $w_j>0$ and scales $\eta_k>0$ with $\eta_k\sum_jw_j\|g_j\|^2\le\mu$. Start from any $\lambda^0\ge0$ and update
--   $$\lambda^{k+1}_j=\min\Bigl\{h_j,\ \max\bigl\{\ell_j,\ \lambda^k_j+\eta_kw_j\bigl(G_j(x(\lambda^k))-B_j\bigr)\bigr\}\Bigr\}.$$
--   Let $D_k=\sum_j(\lambda^k_j-\lambda^*_j)^2/w_j$. Then:
--
--   1. $D_{k+1}\le D_k-\eta_k\,\mu\,\|x(\lambda^k)-x^*\|^2$ for every $k$;
--   2. $\mu\sum_{k<n}\eta_k\,\|x(\lambda^k)-x^*\|^2\le D_0$ for every $n$.
--
--   **Formalization Note.** The step for pollutant $j$ in round $k$ is `η k * w j`. Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (several pollutants; robust pricing rules); Section 1, p. 3 (ETS-II for road transport); Section 5.3, pp. 33-34 (market equilibria of emission-credit markets); Lemma 4.1, p. 25

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- Corridor-clamped pricing with steps `η_k w_j` (`w_j > 0`, `η_k Σ_j w_j ‖g_j‖² ≤ μ`): the weighted distance `Σ_j (λ_{k,j} − λ*_j)² / w_j` to any corridor equilibrium decreases by `η_k μ ‖x(λ_k) − x*‖²` per round, so `μ Σ_{k<n} η_k ‖x(λ_k) − x*‖² ≤ Σ_j (λ_{0,j} − λ*_j)² / w_j`. -/
theorem section_7_price_corridor_separate_steps_variable_scale (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j ≤ ∑ j, (lam k j - ls j) ^ 2 / w j -
      η k * μ * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∀ n, μ * ∑ k ∈ Finset.range n, η k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by sorry

end CarbonPricingTraffic
