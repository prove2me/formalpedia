-- Prove2me | Theorems.hex_fc.hex_16.Thm_CarbonPricingTraffic_section_5_3_cap_and_trade_efficiency_multi
-- name    : CarbonPricingTraffic.section_5_3_cap_and_trade_efficiency_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:46:32.229937+00:00
-- url     : https://prove2.me/theorems/fc167881-6b64-59eb-a348-e284b13ffffd
-- title:
--   Multi-market cap-and-trade equilibria are $\alpha/(1-\beta)$-optimal under the caps
-- statement:
--   Let $\tau$ be $(\alpha,\beta)$-smooth on the set $F$ of feasible flows (Definition 3.1), and write $T(x)=\sum_{i,p}\tau_{i,p}(x)x_{i,p}$ for the total travel time. Consider a cap-and-trade system with **one credit market per pollutant** $j\in J$. Pollutant $j$ has constant emission factors $g_{i,p,j}$, total $G_j(x)=\sum_{i,p}g_{i,p,j}x_{i,p}$, and cap $B_j$. Let $(x,\lambda)$ be a market equilibrium:
--
--   1. $\lambda\in\mathbb R^J_{\ge0}$ and $x\in\mathrm{WE}(\lambda)$;
--   2. $G_j(x)\le B_j$ for all $j$;
--   3. $\lambda_j\,(G_j(x)-B_j)=0$ for all $j$.
--
--   Then
--   $$T(x)\le\frac{\alpha}{1-\beta}\,T(y)\qquad\text{for every feasible flow }y\text{ with }G_j(y)\le B_j\text{ for all }j.$$
--
--   Trading separate permits for several pollutants yields a total travel time within the price-of-anarchy factor of the least travel time compatible with all caps.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33-34 (market equilibria of tradable credit schemes); Section 1, p. 4 (Pricing multiple pollutants); Definition 3.1 and PoA bound, p. 14

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Efficiency of multi-market cap-and-trade** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2: tradable credit schemes with one market per
externality class, Section 5.3, pp. 33-34, "Pricing multiple pollutants", Section 1, p. 4, and the
smoothness argument of Definition 3.1, p. 14). Let `τ` be `(α, β)`-smooth, let the externality classes
`j ∈ J` have constant factors `g_{i,p,j}` and caps `B_j`, and let `(x, λ)` be a market equilibrium:
`λ ≥ 0`, `x ∈ WE(λ)`, `x` respects `B`, and `λ_j (G_j(x) − B_j) = 0` for every `j`. Then
`⟨τ(x), x⟩ ≤ α/(1 − β) · ⟨τ(y), y⟩` for every feasible flow `y` respecting all caps. -/
theorem section_5_3_cap_and_trade_efficiency_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (α β : ℝ) (hs : IsSmooth N τ α β) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (price : J → ℝ) (hp : ∀ j, 0 ≤ price j) (x : N.Flow)
    (hx : x ∈ N.WE τ (Inst.constExt g0) price)
    (hslack : ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0)
    (y : N.Flow) (hy : y ∈ N.feasible) (hyB : N.Respects (Inst.constExt g0) B y) :
    ∑ ip, τ x ip * x ip ≤ α / (1 - β) * ∑ ip, τ y ip * y ip := by sorry

end CarbonPricingTraffic
