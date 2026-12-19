-- Prove2me | Theorems.hex_eb.hex_d1.Thm_CarbonPricingTraffic_section_7_price_corridor_prices_convex
-- name    : CarbonPricingTraffic.section_7_price_corridor_prices_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:05:57.551342+00:00
-- url     : https://prove2.me/theorems/ebd1eaa8-f762-531c-9f50-8208f8b91409
-- title:
--   Corridor equilibrium prices form a convex set
-- statement:
--   This result is the corridor analogue of the convexity of market-equilibrium prices: in a credit market with price floors and ceilings, the corridor-equilibrium prices form a convex set, and they all support one and the same flow.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant per-unit emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, budgets $B_j$, and price corridors $[\ell_j,h_j]$. A corridor equilibrium is a pair $(\lambda,x)$ with $\ell\le\lambda\le h$, $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$, and for every $j$:
--
--   1. $\lambda_j>\ell_j\ \Rightarrow\ G_j(x)\ge B_j$;
--   2. $\lambda_j<h_j\ \Rightarrow\ G_j(x)\le B_j$.
--
--   Let $(\lambda^1,x^1)$ and $(\lambda^2,x^2)$ be corridor equilibria and $t\in[0,1]$. Then
--   $$\Big((1-t)\lambda^1+t\lambda^2,\ x^1\Big)$$
--   is again a corridor equilibrium.
--
--   Consequently, the set of corridor-equilibrium prices is convex. Since corridor-equilibrium flows are unique, every corridor-equilibrium price induces the common corridor-equilibrium flow as an equilibrium.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (market equilibria and the set of market prices); Lemma 4.1, p. 25; Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Corridor equilibrium prices form a convex set, and every corridor price supports every
corridor flow** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 5.3, pp. 33–34, market equilibria of credit markets and the convexity of
the set of market prices; Lemma 4.1, p. 25; Section 1, p. 3, ETS-II). Let `τ` be `μ`-strongly
monotone on the feasible set, `g_j` constant emission factors with budgets `B_j`, and `[lo_j, hi_j]`
price corridors. If `(λ¹, x¹)` and `(λ², x²)` are corridor equilibria and `t ∈ [0, 1]`, then the
convex combination `λ = (1 − t) λ¹ + t λ²` together with the flow `x¹` is again a corridor
equilibrium: `lo ≤ λ ≤ hi`, `x¹ ∈ WE(λ)`, `G_j(x¹) ≥ B_j` when `λ_j > lo_j`, and `G_j(x¹) ≤ B_j` when
`λ_j < hi_j`. -/
theorem section_7_price_corridor_prices_convex (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ)
    (l₁ l₂ : J → ℝ) (x₁ x₂ : N.Flow)
    (h₁ : ∀ j, lo j ≤ l₁ j ∧ l₁ j ≤ hi j) (h₂ : ∀ j, lo j ≤ l₂ j ∧ l₂ j ≤ hi j)
    (hx₁ : x₁ ∈ N.WE τ (Inst.constExt g) l₁) (hx₂ : x₂ ∈ N.WE τ (Inst.constExt g) l₂)
    (hup₁ : ∀ j, lo j < l₁ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁)
    (hdown₁ : ∀ j, l₁ j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j)
    (hup₂ : ∀ j, lo j < l₂ j → B j ≤ Inst.totalExt (Inst.constExt g) j x₂)
    (hdown₂ : ∀ j, l₂ j < hi j → Inst.totalExt (Inst.constExt g) j x₂ ≤ B j)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let l : J → ℝ := fun j => (1 - t) * l₁ j + t * l₂ j
    (∀ j, lo j ≤ l j ∧ l j ≤ hi j) ∧ x₁ ∈ N.WE τ (Inst.constExt g) l ∧
      (∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x₁) ∧
      (∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x₁ ≤ B j) := by sorry

end CarbonPricingTraffic
