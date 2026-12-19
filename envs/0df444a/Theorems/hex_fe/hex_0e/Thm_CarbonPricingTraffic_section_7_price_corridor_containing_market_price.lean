-- Prove2me | Theorems.hex_fe.hex_0e.Thm_CarbonPricingTraffic_section_7_price_corridor_containing_market_price
-- name    : CarbonPricingTraffic.section_7_price_corridor_containing_market_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:26:21.632741+00:00
-- url     : https://prove2.me/theorems/fe0e0149-04ea-599b-ae96-887f721cc594
-- title:
--   A price corridor around a market price is neutral
-- statement:
--   This result shows that a price corridor which contains a market-clearing price leaves the traffic outcome of the credit market unchanged.
--
--   Let $\tau$ be $\mu$-strongly monotone on the set of feasible flows ($\mu>0$). There are pollutants $j\in J$ with constant emission factors $g_j\in\mathbb R^P$, total emissions $G_j(z)=\sum_pg_{j,p}z_p$, and budgets $B_j$.
--
--   Let $(\lambda^*,x^*)$ be a market equilibrium:
--
--   1. $\lambda^*\ge0$ and $x^*\in\mathrm{WE}(\tau+\sum_j\lambda^*_jg_j)$;
--   2. $G_j(x^*)\le B_j$;
--   3. $\lambda^*_j\,(G_j(x^*)-B_j)=0$ for all $j$.
--
--   Let $[\ell_j,h_j]$ be price corridors with $0\le\ell_j\le\lambda^*_j\le h_j$. Let $(\lambda,x)$ be any corridor equilibrium for these corridors:
--
--   1. $\ell\le\lambda\le h$ and $x\in\mathrm{WE}(\tau+\sum_j\lambda_jg_j)$;
--   2. $G_j(x)\ge B_j$ whenever $\lambda_j>\ell_j$;
--   3. $G_j(x)\le B_j$ whenever $\lambda_j<h_j$.
--
--   Then:
--
--   1. $x=x^*$, so the corridor does not change the traffic;
--   2. $G_j(x)\le B_j$ for every $j$, so every budget is met;
--   3. $(\lambda_j-\ell_j)\,(G_j(x)-B_j)=0$ for every $j$, so a price exceeds its floor only if the budget binds.
--
--   This generalizes the [non-binding ceiling result](p2m:theorem/0c4598f8-fa34-5db4-b4c6-e61ff0c5bca9), which is the special case $\ell=0$. A regulator who knows a market-clearing price and places the corridor around it changes nothing in equilibrium.
--
--   **Formalization Note.** Emissions are `Inst.totalExt (Inst.constExt g) j`.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Lemma 4.1, p. 25; Section 1, p. 3 (ETS-II for road transport)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- A price corridor `0 ≤ lo ≤ λ* ≤ hi` around a market-clearing price is neutral: every corridor equilibrium has the market flow, meets all budgets, and prices exceed their floors only on binding budgets. -/
theorem section_7_price_corridor_containing_market_price (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (Inst.totalExt (Inst.constExt g) j xstar - B j) = 0)
    (hin : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (l : J → ℝ) (x : N.Flow) (hl : ∀ j, lo j ≤ l j ∧ l j ≤ hi j)
    (hx : x ∈ N.WE τ (Inst.constExt g) l)
    (hup : ∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x)
    (hdown : ∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j) :
    x = xstar ∧ (∀ j, Inst.totalExt (Inst.constExt g) j x ≤ B j) ∧
      ∀ j, (l j - lo j) * (Inst.totalExt (Inst.constExt g) j x - B j) = 0 := by sorry

end CarbonPricingTraffic
