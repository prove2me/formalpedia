-- Prove2me | Theorems.hex_e5.hex_9c.Thm_CarbonPricingTraffic_section_5_3_market_prices_bounded_iff
-- name    : CarbonPricingTraffic.section_5_3_market_prices_bounded_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:08.670482+00:00
-- url     : https://prove2.me/theorems/e59c4bae-da1b-5299-82a4-aa02a9dfb887
-- title:
--   Market equilibrium prices are bounded iff the budget is strictly feasible
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let the travel time function $\tau$ be continuous on $F$, and let the budget vector $B\in\mathbb R^J$ be respected by some feasible flow. Let $\Lambda^{\mathrm{ME}}\subseteq\mathbb R^J_{\ge0}$ be the set of market equilibrium price vectors: those $\lambda\ge0$ for which some $x\in\mathrm{WE}(\lambda)$ satisfies $G_j(x)\le B_j$ and $\lambda_j(G_j(x)-B_j)=0$ for all $j$. Then
--   $$
--   \Lambda^{\mathrm{ME}}\ \text{is bounded}\iff\text{some } y\in F \text{ satisfies } G_j(y)<B_j \text{ for all } j\in J .
--   $$
--
--   For a single class, Lemma 5.6 and the proof of Theorem 5.3 show that the upper end $\overline\lambda$ of the interval of market equilibrium prices is infinite exactly when $B$ is the minimal feasible budget, i.e. when $B$ is feasible but not strictly feasible. This statement extends the dichotomy to several credit markets and to travel times without a potential.
--
--   **Formalization Note.** Boundedness is `Bornology.IsBounded` in $\mathbb R^J$ with the sup norm. Constant externalities are `Inst.constExt g0`.
-- source:
--   Multi-class generalization of the dichotomy in Lemma 5.6 and the proof of Theorem 5.3 (upper end of the market price interval infinite iff B = B_min) in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, pp. 33-35

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The market equilibrium prices are bounded iff the budget is strictly feasible**
(multi-class generalization of the dichotomy in Lemma 5.6 and Theorem 5.3, Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, pp. 33–35: the
upper end `λ̄` of the interval of market equilibrium prices is infinite if and only if `B` is the
minimal feasible budget). Let `τ` be continuous on `F`, let the externalities be constant, and let
the budget vector `B` be respected by some feasible flow. Then the set of market equilibrium price
vectors is bounded if and only if `B` is strictly feasible. -/
theorem section_5_3_market_prices_bounded_iff (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    Bornology.IsBounded {price : J → ℝ | (∀ j, 0 ≤ price j) ∧
        ∃ x ∈ N.WE τ (Inst.constExt g0) price, N.Respects (Inst.constExt g0) B x ∧
          ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0} ↔
      ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y := by sorry

end CarbonPricingTraffic
