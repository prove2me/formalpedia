-- Prove2me | Theorems.hex_fa.hex_ee.Thm_FiniteEnergyPlane_existsUnique_integralCurve_of_lipschitzWith_of_bounded
-- name    : FiniteEnergyPlane.existsUnique_integralCurve_of_lipschitzWith_of_bounded
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:41:18.044479+00:00
-- url     : https://prove2.me/theorems/faee24be-e62a-58da-89b3-e2e53fe6eb06
-- title:
--   Global integral curves of bounded Lipschitz vector fields
-- statement:
--   Let $E$ be a real Banach space and $f:E\to E$ a globally Lipschitz map with $\|f(y)\|\le B$ for all $y$. Then for every $x\in E$ there is exactly one curve $\gamma:\mathbb{R}\to E$ with $\gamma(0)=x$ and $\gamma'(t)=f(\gamma(t))$ for all $t\in\mathbb{R}$.
--
--   This is the global existence and uniqueness theorem for autonomous ODEs with bounded Lipschitz right-hand side. It provides complete flows for vector fields that are, for example, of class $C^1$ with compact support.
--
--   **Formalization Note** The Lipschitz hypothesis is `LipschitzWith L f`; the integral-curve condition is `∀ t, HasDerivAt γ (f (γ t)) t`.
-- source:
--   Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2 (auxiliary ODE fact)

import Mathlib.Analysis.ODE.ExistUnique

namespace FiniteEnergyPlane

open Set Filter Topology
open scoped NNReal

/-- A bounded, globally Lipschitz vector field `f` on a real Banach space has, through every point
`x`, exactly one integral curve defined on all of `ℝ` with value `x` at time `0`. -/
theorem existsUnique_integralCurve_of_lipschitzWith_of_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (x : E) :
    ∃! γ : ℝ → E, γ 0 = x ∧ ∀ t, HasDerivAt γ (f (γ t)) t := by
  sorry

end FiniteEnergyPlane
