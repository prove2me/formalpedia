-- Prove2me | Theorems.hex_fd.hex_26.Thm_CarbonPricingTraffic_section_5_3_market_kkt_feasible
-- name    : CarbonPricingTraffic.section_5_3_market_kkt_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:17:29.827307+00:00
-- url     : https://prove2.me/theorems/fd26f638-d689-5c5e-a8d8-08c2338c8b9d
-- title:
--   Market equilibria are the primal–dual solutions of (P) for every feasible budget
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let the travel time function $\tau$ be continuous with a convex potential $\Phi$, and let $B\in\mathbb R^J$ be respected by some feasible flow. Strict feasibility is **not** assumed. Call $(x,\lambda)$ a market equilibrium if $\lambda\in\mathbb R^J_{\ge0}$, $x\in\mathrm{WE}(\lambda)$, and $G_j(x)\le B_j$, $\lambda_j(G_j(x)-B_j)=0$ for all $j$. Then:
--
--   1. a flow $x$ belongs to some market equilibrium if and only if it is an optimal solution of
--   $$
--   \text{(P)}\qquad\min_{x\in F}\ \Phi(x)\quad\text{s.t.}\quad G_j(x)\le B_j\ \ (j\in J);
--   $$
--   2. a price vector $\lambda\ge0$ belongs to some market equilibrium if and only if it maximizes the dual function
--   $$
--   q(\mu)=\min_{z\in F}\Bigl(\Phi(z)+\sum_j\mu_jG_j(z)\Bigr)-\sum_j\mu_jB_j
--   $$
--   over $\mathbb R^J_{\ge0}$.
--
--   Because the budget constraints are linear in the flow, the Lagrangian duality of the convex program (P) (Theorem 4.1) holds without a Slater point. Market equilibria of several tradable credit markets are exactly the primal–dual optimal pairs of (P). Without strict feasibility the set of market equilibrium prices may be unbounded, as at the minimal feasible budget in Lemma 5.6.
-- source:
--   Multi-class generalization of the market equilibrium characterization in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (Lemma 5.6, pp. 33-34), with the convex program (P) of Theorem 4.1 (p. 19)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Market equilibria and duality for feasible budgets, several classes** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3,
pp. 33–34, with the convex program (P) and its Lagrangian from Theorem 4.1, p. 19). Let `τ` be
continuous with a convex potential `Φ`, let the externalities be constant and let the budget
vector `B` be respected by some feasible flow (no strict feasibility). Then
1. a flow is a market equilibrium flow if and only if it is an optimal solution of (P);
2. a price vector `λ ≥ 0` is a market equilibrium price vector if and only if it maximizes the
   dual function `q(μ) = min_{z ∈ F} (Φ(z) + ∑_j μ_j G_j(z)) - ∑_j μ_j B_j` over `ℝ^J_{≥0}`. -/
theorem section_5_3_market_kkt_feasible (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g0) B y) :
    (∀ x : N.Flow, (∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE τ (Inst.constExt g0) price ∧
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x) ∧
    ∀ price : J → ℝ, (∀ j, 0 ≤ price j) →
      ((∃ x ∈ N.WE τ (Inst.constExt g0) price, N.Respects (Inst.constExt g0) B x ∧
          ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
        ∀ μ : J → ℝ, (∀ j, 0 ≤ μ j) →
          sInf ((fun z => Φ z + ∑ j, μ j * Inst.totalExt (Inst.constExt g0) j z) '' N.feasible) -
              ∑ j, μ j * B j ≤
            sInf ((fun z => Φ z + ∑ j, price j * Inst.totalExt (Inst.constExt g0) j z) ''
              N.feasible) - ∑ j, price j * B j) := by sorry

end CarbonPricingTraffic
