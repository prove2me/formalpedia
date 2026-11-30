-- Prove2me | Theorems.hex_ff.hex_32.Thm_FiniteEnergyPlane_enorm_sub_le_of_convex_of_ball_subset
-- name    : FiniteEnergyPlane.enorm_sub_le_of_convex_of_ball_subset
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T17:36:20.586856+00:00
-- url     : https://prove2.me/theorems/ff32766f-61ec-50a0-9c72-4dcf41ea7de6
-- title:
--   Oscillation bound for C^1 maps on a convex planar domain with Dg in L^p, p > 2
-- statement:
--   Let $p>2$ and fix radii $0<\rho\le R$. There is a constant $K=K(p,\rho,R)$ with the following property. Let $U\subseteq\mathbb C$ be convex and $z_0\in\mathbb C$ with
--   $$B(z_0,\rho)\subseteq U\subseteq B(z_0,R).$$
--   If $E$ is a real Banach space and $g:\mathbb C\to E$ is of class $C^1$ on $U$, then for every $z\in U$
--   $$\|g(z)-g(z_0)\|\le K\,\|Dg\|_{L^p(U)}.$$
--
--   No regularity or boundary values of $g$ on $\partial U$ are assumed; $\|Dg\|_{L^p(U)}$ may be infinite, in which case the bound is vacuous.
--
--   Role: a uniform oscillation (and, with $g(z_0)$, sup) bound for $W^{1,p}$ maps on convex domains such as half-balls touching the real axis, for maps known to be smooth only in the open domain. The constant does not depend on $U$, $z_0$ or $g$, only on $p$ and the two radii.
--
--   **Formalization Note** The norm is the extended norm `‖·‖ₑ`, and the right side is `ENNReal.ofReal K * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U)`; $C^1$ on $U$ is `ContDiffOn ℝ 1 g U`; $Dg$ is `fderiv ℝ g`. The constant is chosen before $U$, $z_0$ and $g$.
-- source:
--   D. Gilbarg and N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, § 7.8

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- Oscillation bound on a convex planar domain, `p > 2`. Fix radii `0 < ρ ≤ R`. There is a
constant `K` (depending only on `p`, `ρ`, `R`) such that for every convex set `U ⊆ ℂ` and every
`z₀ ∈ ℂ` with `B(z₀, ρ) ⊆ U ⊆ B(z₀, R)`, every map `g : ℂ → E` into a real Banach space that is
`C¹` on `U`, and every `z ∈ U`,
`‖g z - g z₀‖ ≤ K ‖Dg‖_{L^p(U)}`.
No regularity of `g` on the boundary of `U` is assumed. -/
theorem enorm_sub_le_of_convex_of_ball_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) (ρ R : ℝ) (hρ : 0 < ρ)
    (hρR : ρ ≤ R) :
    ∃ K : ℝ, ∀ (U : Set ℂ) (z₀ : ℂ), Convex ℝ U → ball z₀ ρ ⊆ U → U ⊆ ball z₀ R →
      ∀ g : ℂ → E, ContDiffOn ℝ 1 g U → ∀ z ∈ U,
        ‖g z - g z₀‖ₑ ≤ ENNReal.ofReal K *
          eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U) := by
  sorry

end FiniteEnergyPlane
