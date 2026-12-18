-- Prove2me | Theorems.hex_f2.hex_bf.Thm_CarbonPricingTraffic_section_7_cordon_floor
-- name    : CarbonPricingTraffic.section_7_cordon_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:55:35.206698+00:00
-- url     : https://prove2.me/theorems/f2bf8c3c-2129-58e1-ae98-86f3802b66ba
-- title:
--   A cordon charge cannot eliminate captive trips
-- statement:
--   Let $C$ be the set of commodity–path pairs $(i,p)$ whose path $p$ uses at least one edge of the city center. Cordon pricing (Section 6.3) uses the externality
--   $$g_{i,p}=\begin{cases}1,&(i,p)\in C,\\0,&\text{otherwise},\end{cases}$$
--   so that $G(x)=\sum_{(i,p)\in C}x_{i,p}$ is the flow entering the city center. Call commodity $i$ *captive* if every path $p\in P_i$ lies in $C$; this happens, for example, when its origin or destination lies inside the cordon. Let
--   $$D_C=\sum_{i\ \text{captive}}d_i .$$
--   If the travel times $\tau$ are continuous on the set $F$ of feasible flows, then:
--
--   1. $G(x)\ge D_C$ for every feasible flow $x$;
--   2. $G(x)=D_C$ for some feasible flow $x$, so $D_C$ is the minimum feasible cordon flow;
--   3. there is a price $t_0\ge0$ such that for every permit price $t\ge t_0$, every Wardrop equilibrium $x\in\mathrm{WE}(t)$ satisfies $G(x)=D_C$.
--
--   This makes precise the observation of Sections 6.3 and 7 that a cordon charge cannot eliminate trips whose origin or destination lies inside the charged area. A high enough charge removes exactly the non-captive traffic from the city center and nothing more.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, p. 39 (cordon externality; 'a big share of carbon emission in the city center stems from users whose origin or destination lies in the city center') and Section 7, p. 40 ('a cordon charge cannot eliminate trips whose origin or destination lies inside the charged area'); Corollary 3.1, p. 13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A cordon charge cannot eliminate trips that must enter the cordon** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.3, p. 39, and
Section 7, p. 40: "a cordon charge cannot eliminate trips whose origin or destination lies inside
the charged area"). Let `C` be the set of commodity–path pairs whose path uses a city-center edge,
with cordon externality `g_{i,p} = 1` on `C` and `0` otherwise, so that `G(x)` is the flow entering
the city center. Call a commodity *captive* if all its paths lie in `C`. Let `τ` be continuous on
`F`. Then:
1. every feasible flow sends at least the total captive demand `D_C = ∑_{i captive} d_i` into the
   city center;
2. some feasible flow sends exactly `D_C` into the city center;
3. there is a price `t₀ ≥ 0` such that for every permit price `t ≥ t₀` every Wardrop equilibrium
   sends exactly `D_C` into the city center. -/
theorem section_7_cordon_floor (N : Inst) (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (C : Set N.Path) [DecidablePred (· ∈ C)] :
    (∀ x ∈ N.feasible, ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0) ≤
      N.G1 (fun ip => if ip ∈ C then 1 else 0) x) ∧
    (∃ x ∈ N.feasible, N.G1 (fun ip => if ip ∈ C then 1 else 0) x =
      ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0)) ∧
    ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ (fun ip => if ip ∈ C then 1 else 0) t,
      N.G1 (fun ip => if ip ∈ C then 1 else 0) x =
        ∑ i, (if ∀ p, (⟨i, p⟩ : N.Path) ∈ C then N.d i else 0) := by sorry

end CarbonPricingTraffic
