-- Prove2me | Theorems.hex_e4.hex_81.Thm_CarbonPricingTraffic_section_3_2_carbon_inclusive_poa_general
-- name    : CarbonPricingTraffic.section_3_2_carbon_inclusive_poa_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:31:30.180767+00:00
-- url     : https://prove2.me/theorems/e4814fc7-4e33-58c8-bb6e-82bc4f369a01
-- title:
--   Carbon pricing with load-dependent emissions: price of anarchy $\max\alpha/(1-\max\beta)$
-- statement:
--   Let the travel times $\tau$ be $(\alpha_1,\beta_1)$-smooth on the set $F$ of feasible flows (Definition 3.1). Let the emissions be described by a possibly **load-dependent** emission function $g:F\to\mathbb R^{\mathcal P}_{\ge0}$ that is $(\alpha_2,\beta_2)$-smooth; for example, emissions per vehicle that grow with congestion. Let the carbon price be $\sigma\ge0$, and consider the carbon-inclusive social cost
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sigma\sum_{i,p}g_{i,p}(x)\,x_{i,p}.$$
--   Put $\alpha=\max(\alpha_1,\alpha_2)$ and $\beta=\max(\beta_1,\beta_2)$. Then every Wardrop equilibrium $x\in\mathrm{WE}(\sigma)$ for the priced costs $\tau+\sigma g$ satisfies
--   $$S(x)\le\frac{\alpha}{1-\beta}\,S(y)\qquad\text{for every }y\in F.$$
--
--   Constant nonnegative emission factors are $(1,0)$-smooth, so this contains the constant-emission case with factor $\alpha_1/(1-\beta_1)$ when $\alpha_1\ge1$. For BPR-shaped travel times and emissions both parameters are $(1,4\cdot5^{-5/4})$, giving about $2.151$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Definition 3.1 and PoA bound, p. 14; smooth externalities in Theorem 3.4, p. 14; carbon pricing model with externality functions g(x), Section 1, p. 4, and Section 2, p. 9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Carbon pricing with congestion-dependent emissions: price of anarchy for the carbon-inclusive
social cost** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: Definition 3.1 and the price-of-anarchy bound after it, p. 14, for travel times
and for the externality functions of Theorem 3.4, p. 14, in the carbon-pricing model of Section 1,
p. 4, with load-dependent externalities `g(x)`). Let the travel times `τ` be `(α₁, β₁)`-smooth and the
emission function `g` be `(α₂, β₂)`-smooth, and let `σ ≥ 0` be the carbon price. With
`α = max α₁ α₂`, `β = max β₁ β₂`, every Wardrop equilibrium `x ∈ WE(σ)` satisfies
`⟨τ(x), x⟩ + σ ⟨g(x), x⟩ ≤ α/(1 − β) · (⟨τ(y), y⟩ + σ ⟨g(y), y⟩)` for every feasible `y`. -/
theorem section_3_2_carbon_inclusive_poa_general (N : Inst) (τ g : N.Flow → N.Flow)
    (α₁ β₁ α₂ β₂ : ℝ) (hτ : IsSmooth N τ α₁ β₁) (hg : IsSmooth N g α₂ β₂) (σ : ℝ) (hσ : 0 ≤ σ)
    (x : N.Flow) (hx : x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => σ)) (y : N.Flow)
    (hy : y ∈ N.feasible) :
    ∑ ip, τ x ip * x ip + σ * ∑ ip, g x ip * x ip ≤
      max α₁ α₂ / (1 - max β₁ β₂) * (∑ ip, τ y ip * y ip + σ * ∑ ip, g y ip * y ip) := by sorry

end CarbonPricingTraffic
