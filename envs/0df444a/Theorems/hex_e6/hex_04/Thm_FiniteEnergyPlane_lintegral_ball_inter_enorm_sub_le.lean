-- Prove2me | Theorems.hex_e6.hex_04.Thm_FiniteEnergyPlane_lintegral_ball_inter_enorm_sub_le
-- name    : FiniteEnergyPlane.lintegral_ball_inter_enorm_sub_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T20:31:59.296355+00:00
-- url     : https://prove2.me/theorems/e604425a-5de5-5bc9-a53f-27d5c75cf243
-- title:
--   Oscillation integrals of C^1 functions on the closed disk over small balls are bounded by r^{3-2/p} times the L^p norm of the derivative
-- statement:
--   Let $D\subset\mathbb{C}$ be the closed unit disk, $D^\circ$ the open disk and $p>2$. There is a constant $C_0$ such that every $C^1$ function $u:D\to\mathbb{C}$ satisfies, for all $x\in D$ and $r>0$,
--   $$\int_{B(x,r)\cap D^\circ}|u(z)-u(x)|\,dz\;\le\;C_0\,r^{\,3-2/p}\,\|Du\|_{L^p(D^\circ)} .$$
--
--   Role: the local oscillation estimate on the disk, valid up to the boundary, from which Hölder bounds of Morrey type on the closed disk follow.
--
--   **Formalization Note** $C^1$ on $D$ is `ContDiffOn ℝ 1 u (closedBall 0 1)`, $Du$ is `fderiv ℝ u`, the left side is a lower Lebesgue integral of `‖u z - u x‖ₑ` over `ball x r ∩ ball 0 1`, and the norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`.
-- source:
--   Morrey-type oscillation estimate on convex domains (D. Gilbarg, N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, Springer (2001), Lemma 7.16)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Let `p > 2`. There is `C₀` such that every `C¹` function `u` on the closed unit disk `D`
satisfies, for `x ∈ D` and `r > 0`,
`∫_{B(x,r) ∩ D°} |u z - u x| dz ≤ C₀ r^{3 - 2/p} ‖Du‖_{L^p(D°)}`. -/
theorem lintegral_ball_inter_enorm_sub_le (p : ℝ) (hp : 2 < p) :
    ∃ C₀ : ℝ≥0, ∀ u : ℂ → ℂ, ContDiffOn ℝ 1 u (closedBall 0 1) →
      ∀ x ∈ closedBall (0 : ℂ) 1, ∀ r : ℝ, 0 < r →
        ∫⁻ z in ball x r ∩ ball 0 1, ‖u z - u x‖ₑ ≤
          C₀ * ENNReal.ofReal (r ^ (3 - 2 / p)) *
            eLpNorm (fun z => fderiv ℝ u z) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  sorry

end FiniteEnergyPlane
