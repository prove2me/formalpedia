-- Prove2me | Theorems.hex_ea.hex_13.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_tendstoUniformlyOn_convex
-- name    : FiniteEnergyPlane.hasFDerivWithinAt_of_tendstoUniformlyOn_convex
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T08:54:08.156518+00:00
-- url     : https://prove2.me/theorems/ea13aad7-9bd3-4be4-905e-d3dc7efcad4e
-- title:
--   Derivative within a convex set of a limit of maps whose derivatives converge uniformly on compact sets
-- statement:
--   Let $X$ and $Z$ be real normed spaces and $s\subseteq X$ convex. Let $F_\nu:X\to Z$ have a derivative $G_\nu(x)\in\mathcal L(X,Z)$ within $s$ at every $x\in s$, with each $G_\nu$ continuous on $s$. Suppose $F_\nu\to f$ pointwise on $s$ and $G_\nu\to g$ uniformly on every compact subset of $s$. Then $g$ is continuous on $s$ and, for every $x\in s$,
--   $$f(y)=f(x)+g(x)(y-x)+o(\|y-x\|)\qquad(y\to x,\ y\in s),$$
--   that is, $g(x)$ is the derivative of $f$ within $s$ at $x$.
--
--   Role: identifies derivatives of limits up to the boundary of a convex domain, where $s$ need not be open.
--
--   **Formalization Note** Derivatives within $s$ are `HasFDerivWithinAt`; uniform convergence is `TendstoUniformlyOn` along `atTop`.
-- source:
--   Standard real analysis

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace FiniteEnergyPlane

open Metric Filter Topology Set

/-- Let `s` be a convex set in a real normed space `X` and `Z` a real normed space. Let `F ν : X → Z` have
derivatives `G ν x` within `s` at every `x ∈ s`, with each `G ν` continuous on `s`. If `F ν → f` pointwise on `s`
and `G ν → g` uniformly on every compact subset of `s`, then `g` is continuous on `s` and `f` has derivative
`g x` within `s` at every `x ∈ s`. -/
theorem hasFDerivWithinAt_of_tendstoUniformlyOn_convex {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set X} (hs : Convex ℝ s)
    (F : ℕ → X → Z) (G : ℕ → X → X →L[ℝ] Z)
    (hF : ∀ ν, ∀ x ∈ s, HasFDerivWithinAt (F ν) (G ν x) s x) (hG : ∀ ν, ContinuousOn (G ν) s)
    (f : X → Z) (g : X → X →L[ℝ] Z) (hf : ∀ x ∈ s, Tendsto (fun ν => F ν x) atTop (𝓝 (f x)))
    (hg : ∀ K ⊆ s, IsCompact K → TendstoUniformlyOn G g atTop K) :
    ContinuousOn g s ∧ ∀ x ∈ s, HasFDerivWithinAt f (g x) s x := by
  sorry

end FiniteEnergyPlane
