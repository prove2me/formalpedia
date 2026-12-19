-- Prove2me | Theorems.hex_dd.hex_4e.Thm_CarbonPricingTraffic_section_1_2_credit_price_unique
-- name    : CarbonPricingTraffic.section_1_2_credit_price_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:07:58.656292+00:00
-- url     : https://prove2.me/theorems/dd4eec35-19b6-5fa0-bd82-de0e305e7409
-- title:
--   Uniqueness of the credit market price when two used routes differ in credit charge
-- statement:
--   Section 1.2 of the paper recalls that Yang and Wang "provided sufficient conditions for the uniqueness of the market equilibrium price" of a tradable credit scheme, and Section 5.3 shows that the price need not be unique in general ([an instance with price set $[0,1]$](p2m:theorem/4d07f300-17cd-5f3d-aa33-45ffffb1e4ed)). This theorem gives such a sufficient condition.
--
--   A credit scheme issues $B$ credits and charges $g_{i,p}$ credits for path $p$ of commodity $i$. A *market equilibrium* is a pair $(t,x)$ of a credit price $t\ge0$ and a flow $x$ such that:
--
--   1. $x$ is a Wardrop equilibrium for the costs $\tau_{i,p}(x)+t\,g_{i,p}$;
--   2. $G(x)=\sum_{i,p}g_{i,p}x_{i,p}\le B$;
--   3. $t\,(G(x)-B)=0$.
--
--   **Theorem.** Let $\tau$ be strictly monotone on the feasible set $F$, i.e. $\langle\tau(x)-\tau(y),x-y\rangle>0$ for distinct $x,y\in F$. Let $(t_1,x_1)$ and $(t_2,x_2)$ be market equilibria. If in $x_1$ some commodity $i$ sends positive flow on two paths $p,q$ with different credit charges $g_{i,p}\ne g_{i,q}$, then
--   $$
--   t_1=t_2\qquad\text{and}\qquad x_1=x_2 .
--   $$
--
--   So the price is pinned down as soon as some traveller population is indifferent between two routes that consume different numbers of credits: the price is the exchange rate between their travel-time difference and their credit difference. When every commodity uses only routes with equal charges, the price can move in an interval without changing the flow, as in the nonuniqueness example.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Yang and Wang [62]: sufficient conditions for uniqueness of the market equilibrium price); market equilibria as in Section 5.3, pp. 33-34

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A sufficient condition for a unique credit price** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8: Yang and Wang "provided
sufficient conditions for the uniqueness of the market equilibrium price"; market equilibria of a
tradable credit scheme as in Section 5.3, pp. 33–34). Let `τ` be strictly monotone on `F`, let the
credit charges `g` be constant and `B` the number of issued credits. Let `(t₁, x₁)` and `(t₂, x₂)`
be market equilibria: `t_k ≥ 0`, `x_k ∈ WE(t_k)`, `G(x_k) ≤ B` and `t_k (G(x_k) - B) = 0`. If in
`x₁` some commodity uses two paths `p, q` with different credit charges `g_p ≠ g_q`, then
`t₁ = t₂` and `x₁ = x₂`: the market price is unique. -/
theorem section_1_2_credit_price_unique (N : Inst) (τ : N.Flow → N.Flow)
    (hsmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (B : ℝ) (t₁ t₂ : ℝ) (x₁ x₂ : N.Flow)
    (ht₁ : 0 ≤ t₁) (hx₁ : x₁ ∈ N.WE1 τ g0 t₁) (hB₁ : N.G1 g0 x₁ ≤ B)
    (hc₁ : t₁ * (N.G1 g0 x₁ - B) = 0)
    (ht₂ : 0 ≤ t₂) (hx₂ : x₂ ∈ N.WE1 τ g0 t₂) (hB₂ : N.G1 g0 x₂ ≤ B)
    (hc₂ : t₂ * (N.G1 g0 x₂ - B) = 0)
    (i : N.I) (p q : N.P i) (hp : 0 < x₁ ⟨i, p⟩) (hq : 0 < x₁ ⟨i, q⟩)
    (hg : g0 ⟨i, p⟩ ≠ g0 ⟨i, q⟩) :
    t₁ = t₂ ∧ x₁ = x₂ := by sorry

end CarbonPricingTraffic
