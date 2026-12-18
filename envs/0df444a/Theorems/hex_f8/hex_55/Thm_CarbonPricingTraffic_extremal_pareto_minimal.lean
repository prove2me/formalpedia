-- Prove2me | Theorems.hex_f8.hex_55.Thm_CarbonPricingTraffic_extremal_pareto_minimal
-- name    : CarbonPricingTraffic.extremal_pareto_minimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:53.489723+00:00
-- url     : https://prove2.me/theorems/f855e5ea-fede-5e62-be3e-f542b1e78e5d
-- title:
--   Extremal budget vectors are Pareto-minimal
-- statement:
--   Fix a routing instance with externality functions $g$, and call a budget vector $B\in\mathbb R^J_{\ge0}$ feasible if some feasible flow $x$ satisfies $G_j(x)\le B_j$ for all $j$ (Definition 2.2). Then:
--
--   1. The set of feasible budget vectors is upward closed: if $B$ is feasible and $B\le B'$ componentwise, then $B'$ is feasible.
--   2. Every extremal budget vector is Pareto-minimal. Here $B$ is extremal if it is not a nontrivial convex combination $\theta B_1+(1-\theta)B_2$, $\theta\in(0,1)$, of two distinct feasible budget vectors. It is Pareto-minimal if no feasible $B'\ne B$ satisfies $B'\le B$.
--
--   The proof of Theorem 3.3 uses this as the first step, "every extremal budget vector is also Pareto-minimal". It is needed so that the separating price vector $\lambda$ yields an equilibrium with $G(x^*)=B$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, p. 12 ('every extremal budget vector is also Pareto-minimal'); definitions on pp. 11-12

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Extremal budgets are Pareto-minimal** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, p. 12: "every extremal
budget vector is also Pareto-minimal"). The set of feasible budget vectors is upward closed, and
every extremal budget vector is Pareto-minimal. -/
theorem extremal_pareto_minimal (N : Inst) {J : Type} [Fintype J] (g : J → N.Flow → N.Flow)
    (B : J → ℝ) :
    (N.BudgetFeasible g B → ∀ B' : J → ℝ, B ≤ B' → N.BudgetFeasible g B') ∧
    (N.Extremal g B → N.ParetoMinimal g B) := by sorry

end CarbonPricingTraffic
