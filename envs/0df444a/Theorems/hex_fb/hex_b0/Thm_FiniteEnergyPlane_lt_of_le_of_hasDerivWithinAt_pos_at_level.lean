-- Prove2me | Theorems.hex_fb.hex_b0.Thm_FiniteEnergyPlane_lt_of_le_of_hasDerivWithinAt_pos_at_level
-- name    : FiniteEnergyPlane.lt_of_le_of_hasDerivWithinAt_pos_at_level
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:41:12.29123+00:00
-- url     : https://prove2.me/theorems/fbb0d560-4441-598f-9c44-9a922492a658
-- title:
--   A function with positive derivative at a level cannot cross it downward
-- statement:
--   Let $g:\mathbb{R}\to\mathbb{R}$ be continuous on $[s,t]$ with $s<t$, and let $q\in\mathbb{R}$. Suppose that at every $u\in[s,t]$ with $g(u)=q$, $g$ has a derivative within $[s,t]$ at $u$ and this derivative is positive. If $g(s)\ge q$, then $g(t)>q$.
--
--   This is a one-dimensional trapping statement: a level set at which the function always increases can only be crossed upward. It is used to show that sublevel and superlevel sets of a Lyapunov-type function are invariant in one time direction along integral curves.
--
--   **Formalization Note** The derivative hypothesis is `HasDerivWithinAt g d (Set.Icc s t) u` with `0 < d`, required only at points where `g u = q`.
-- source:
--   Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2 (auxiliary ODE fact)

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

namespace FiniteEnergyPlane

open Set Filter Topology

/-- A real function, continuous on `[s, t]`, whose derivative within `[s, t]` is positive at every
point where it takes the value `q`, cannot go from a value `≥ q` at `s` to a value `≤ q` at `t`. -/
theorem lt_of_le_of_hasDerivWithinAt_pos_at_level {g : ℝ → ℝ} {s t q : ℝ} (hst : s < t)
    (hg : ContinuousOn g (Icc s t))
    (hd : ∀ u ∈ Icc s t, g u = q → ∃ d, 0 < d ∧ HasDerivWithinAt g d (Icc s t) u)
    (hs : q ≤ g s) : q < g t := by
  sorry

end FiniteEnergyPlane
