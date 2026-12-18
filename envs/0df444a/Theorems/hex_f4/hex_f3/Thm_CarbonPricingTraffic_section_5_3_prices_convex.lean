-- Prove2me | Theorems.hex_f4.hex_f3.Thm_CarbonPricingTraffic_section_5_3_prices_convex
-- name    : CarbonPricingTraffic.section_5_3_prices_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:38:58.80905+00:00
-- url     : https://prove2.me/theorems/f4f36e03-fb26-54b1-865c-fadac1881e68
-- title:
--   Tradable credits: the market equilibrium prices form an interval (via duality)
-- statement:
--   Let the travel times $\tau$ have a convex potential $\Phi$, and let $(B,g)$ be a feasible tradable credit scheme with $B\ge0$ credits and constant charges $g_{i,p}\ge0$. Then the set
--   $$
--   \{\lambda\ge0:\ \lambda\text{ is a market equilibrium price of }(B,g)\}
--   $$
--   is convex, i.e. an interval.
--
--   This is the interval part of Lemma 5.6, obtained here by convex duality instead of the paper's monotonicity and limit argument. The market equilibrium prices are the maximizers of the concave dual function $\lambda\mapsto\min_{y\in F}\bigl(\Phi(y)+\lambda G(y)\bigr)-\lambda B$, and the set of maximizers of a concave function is convex.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 5.6, Section 5.3, p. 34 (interval property; alternative proof by duality)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

namespace CarbonPricingTraffic

/-- **The market equilibrium prices form an interval** (the interval part of Lemma 5.6 of Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
p. 34, obtained by duality). Let `τ` have a convex potential `Φ`, and let `(B, g)` be a feasible
tradable credit scheme with constant charges `g_{i,p} ≥ 0` and `B ≥ 0`. Then the set of market
equilibrium prices is a convex subset of `ℝ_{≥0}`. -/
theorem section_5_3_prices_convex (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    Convex ℝ {t : ℝ | 0 ≤ t ∧ N.IsMarketEqPrice τ g0 B t} := by sorry

end CarbonPricingTraffic
