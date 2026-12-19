-- Prove2me | Theorems.hex_f9.hex_6b.Thm_CarbonPricingTraffic_section_7_speed_dependent_congested_regime
-- name    : CarbonPricingTraffic.section_7_speed_dependent_congested_regime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:11:36.274678+00:00
-- url     : https://prove2.me/theorems/f96b3f18-2ce2-53cd-a36e-712a212ce0b3
-- title:
--   Congested-regime speed-dependent emissions keep the priced game monotone
-- statement:
--   Section 7 of the paper proposes speed-dependent emission functions. Standard emission curves (e.g. COPERT) are U-shaped in speed: below the optimal cruising speed, emissions per kilometre fall as the speed rises. This theorem shows that in this congested regime, carbon pricing keeps the routing game monotone, so equilibria have the usual good structure.
--
--   Consider a routing game in which every path $p$ has its own travel-time function $t_p(x_p)$ of its flow, as in a network of parallel routes. Assume:
--
--   1. each $t_p$ is continuous, nondecreasing and positive on $[0,\infty)$;
--   2. each path has a positive length $\ell_p>0$;
--   3. for each pollutant $j$ in a finite set $J$, the emission rate per unit distance $e_j(v)$ is continuous and nonincreasing in the speed $v>0$;
--   4. the prices are nonnegative, $\lambda_j\ge0$.
--
--   The emissions are speed-dependent:
--
--   $$
--   g_{p,j}(x)=\ell_p\,e_j\!\left(\frac{\ell_p}{t_p(x_p)}\right),
--   \qquad
--   c^\lambda_p(x)=t_p(x_p)+\sum_{j\in J}\lambda_j\,g_{p,j}(x).
--   $$
--
--   Then:
--
--   1. the priced cost is monotone on the feasible flows: $\sum_p\bigl(c^\lambda_p(x)-c^\lambda_p(y)\bigr)(x_p-y_p)\ge0$;
--   2. the set $\mathrm{WE}(\lambda)$ of Wardrop equilibria is nonempty, convex and compact;
--   3. if every $t_p$ is strictly increasing on $[0,\infty)$, the Wardrop equilibrium is unique.
--
--   Congestion lowers the speed, which raises the emission rate, so the emission charge grows with the flow and reinforces the travel-time term. In the free-flow branch of the U-shaped curve, where emissions per kilometre rise with speed, this argument fails.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: calibrating with speed-dependent emission functions; Section 1.2, p. 8: Smith's variational inequality and uniqueness for monotone costs

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Speed-dependent emissions in the congested regime keep the priced game monotone**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 7, p. 40, calibration with speed-dependent emission functions;
Smith's monotone variational inequality, Section 1.2, p. 8). Let every path `p` have its own
travel-time function `t_p(x_p)`, continuous, nondecreasing and positive on `[0, ∞)`, a positive
length `ℓ_p`, and let every pollutant `j` have an emission rate per unit distance `e_j(v)` that
is continuous and nonincreasing in the speed `v > 0` (the congested branch of the usual
U-shaped emission curves). With emissions `g_{p,j}(x) = ℓ_p · e_j(ℓ_p / t_p(x_p))` and prices
`λ ≥ 0`:
1. the priced cost `c^λ` is monotone on the feasible flows;
2. the set `WE(λ)` of Wardrop equilibria is nonempty, convex and compact;
3. if every `t_p` is strictly increasing on `[0, ∞)`, the equilibrium is unique. -/
theorem section_7_speed_dependent_congested_regime (N : Inst) {J : Type} [Fintype J]
    (t : N.Path → ℝ → ℝ) (htc : ∀ ip, ContinuousOn (t ip) (Set.Ici 0))
    (htm : ∀ ip, MonotoneOn (t ip) (Set.Ici 0)) (htp : ∀ ip, ∀ s, 0 ≤ s → 0 < t ip s)
    (ℓ : N.Path → ℝ) (hℓ : ∀ ip, 0 < ℓ ip)
    (e : J → ℝ → ℝ) (hec : ∀ j, ContinuousOn (e j) (Set.Ioi 0))
    (hea : ∀ j, AntitoneOn (e j) (Set.Ioi 0)) (price : J → ℝ) (hprice : ∀ j, 0 ≤ price j) :
    let τ : N.Flow → N.Flow := fun x ip => t ip (x ip)
    let g : J → N.Flow → N.Flow := fun j x ip => ℓ ip * e j (ℓ ip / τ x ip)
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip,
      (Inst.pricedCost τ g price x ip - Inst.pricedCost τ g price y ip) * (x ip - y ip)) ∧
    (N.WE τ g price).Nonempty ∧ Convex ℝ (N.WE τ g price) ∧ IsCompact (N.WE τ g price) ∧
    ((∀ ip, StrictMonoOn (t ip) (Set.Ici 0)) → ∃! x, x ∈ N.WE τ g price) := by sorry

end CarbonPricingTraffic
