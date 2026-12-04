-- Prove2me | Theorems.hex_fa.hex_1e.Thm_FiniteEnergyPlane_exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact
-- name    : FiniteEnergyPlane.exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:41:13.969546+00:00
-- url     : https://prove2.me/theorems/fa1e569f-ed59-58d7-8ec8-655845ffde19
-- title:
--   Uniform time bound for a quantity increasing at a positive rate on a compact set
-- statement:
--   Let $K$ be a compact subset of a topological space $X$, and let $V,W:X\to\mathbb{R}$ be continuous on $K$ with $W>0$ on $K$. Then there is $T\in\mathbb{R}$ such that for every curve $\gamma:\mathbb{R}\to X$ and every interval $[a,b]$, if $\gamma(t)\in K$ and $\tfrac{d}{dt}V(\gamma(t))=W(\gamma(t))$ for all $t\in[a,b]$, then $b-a\le T$.
--
--   In dynamical terms: a curve along which a bounded quantity increases at a rate bounded below by the positive quantity $W$ cannot remain in a compact set for an arbitrarily long time. It is used to show that a curve has to leave a compact region where a Lyapunov function strictly increases.
--
--   **Formalization Note** The derivative hypothesis is `HasDerivAt (fun s => V (γ s)) (W (γ t)) t` for `t ∈ Set.Icc a b`.
-- source:
--   Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2 (auxiliary ODE fact)

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact

namespace FiniteEnergyPlane

open Set

/-- Let `K` be a compact set and `V, W : X → ℝ` continuous on `K` with `W > 0` on `K`. There is a
uniform bound `T` on the length of every time interval `[a, b]` during which a curve `γ` stays in
`K` while `V ∘ γ` has derivative `W ∘ γ`. -/
theorem exists_sub_le_of_hasDerivAt_comp_of_mem_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {V W : X → ℝ} (hV : ContinuousOn V K)
    (hW : ContinuousOn W K) (hWpos : ∀ z ∈ K, 0 < W z) :
    ∃ T : ℝ, ∀ (γ : ℝ → X) (a b : ℝ), a ≤ b → (∀ t ∈ Icc a b, γ t ∈ K) →
      (∀ t ∈ Icc a b, HasDerivAt (fun s => V (γ s)) (W (γ t)) t) → b - a ≤ T := by
  sorry

end FiniteEnergyPlane
