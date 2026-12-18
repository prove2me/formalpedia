-- Prove2me | Theorems.hex_e0.hex_4e.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_optimal_multi
-- name    : CarbonPricingTraffic.section_5_3_market_equilibrium_iff_optimal_multi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:07:42.58747+00:00
-- url     : https://prove2.me/theorems/e04ef934-dc33-5c38-aa41-e758d33e12b4
-- title:
--   Multi-class market equilibria are exactly the solutions of (P)
-- statement:
--   Let $J$ be a finite set of externality classes with constant externality factors $g_{i,p,j}$, so that $G_j(x)=\sum_{(i,p)}g_{i,p,j}x_{i,p}$. Let the travel time function $\tau$ be continuous with a convex potential $\Phi$, and let $B\in\mathbb R^J$ be strictly feasible: some $y\in F$ has $G_j(y)<B_j$ for all $j$. For a flow $x$ the following are equivalent:
--
--   1. $x$ is a *market equilibrium flow*: there are prices $\lambda\in\mathbb R^J_{\ge0}$ with $x\in\mathrm{WE}(\lambda)$ and, for all $j$,
--   $$
--   G_j(x)\le B_j,\qquad\lambda_j\bigl(G_j(x)-B_j\bigr)=0 ;
--   $$
--   2. $x$ is an optimal solution of the convex program
--   $$
--   \text{(P)}\qquad\min_{x\in F}\ \Phi(x)\quad\text{s.t.}\quad G_j(x)\le B_j\ \ (j\in J).
--   $$
--
--   This extends to several credit markets the statement that, for a single class, market equilibria of a tradable credit scheme are exactly the optimal solutions of (P). Under strict feasibility, the converse of Theorem 4.1 holds for constant externalities without assuming Pareto-minimality (compare Corollary 4.1), once complementary slackness is required.
--
--   **Formalization Note.** (P) is `IsOptimalP` with constraint functions $G_j$; constant externalities are `Inst.constExt g0`.
-- source:
--   Multi-class generalization of the market-equilibrium characterization in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3 (pp. 33-34), related to Theorem 4.1 and Corollary 4.1 (pp. 19-21)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Market equilibria are exactly the solutions of (P), several classes** (multi-class version
of the equivalence between market equilibria and the convex program (P), Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5.3, pp. 33–34,
and Theorem 4.1 / Corollary 4.1, pp. 19–21). Let `τ` be continuous with a convex potential `Φ`,
let the externalities be constant, and let `B` be strictly feasible. Then a flow `x` admits
prices `λ ≥ 0` with `x ∈ WE(λ)`, `x` respecting `B` and `λ_j (G_j(x) - B_j) = 0` for all `j`, if
and only if `x` is an optimal solution of `(P)`: `min Φ(x)` over `x ∈ F` with `G_j(x) ≤ B_j`. -/
theorem section_5_3_market_equilibrium_iff_optimal_multi (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) (B : J → ℝ)
    (hB : ∃ y ∈ N.feasible, N.StrictlyRespects (Inst.constExt g0) B y) (x : N.Flow) :
    (∃ price : J → ℝ, (∀ j, 0 ≤ price j) ∧ x ∈ N.WE τ (Inst.constExt g0) price ∧
        N.Respects (Inst.constExt g0) B x ∧
        ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0) ↔
      N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt g0) j y) B x := by sorry

end CarbonPricingTraffic
