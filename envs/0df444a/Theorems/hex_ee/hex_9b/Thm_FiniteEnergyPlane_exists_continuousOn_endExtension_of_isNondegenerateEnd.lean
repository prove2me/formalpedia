-- Prove2me | Theorems.hex_ee.hex_9b.Thm_FiniteEnergyPlane_exists_continuousOn_endExtension_of_isNondegenerateEnd
-- name    : FiniteEnergyPlane.exists_continuousOn_endExtension_of_isNondegenerateEnd
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T17:11:12.542559+00:00
-- url     : https://prove2.me/theorems/ee9b56bd-14be-5336-9864-3540b2c56867
-- title:
--   A nondegenerate end extends continuously to the puncture in polar coordinates
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be a strictly star-shaped level, $r>0$, $z\in\mathbb C$, and let $u:\mathbb C\to\mathbb R^{2n+2}$ be continuous and nonvanishing on the punctured closed disk $\bar D_r(z)\setminus\{z\}$. Suppose that along the cylindrical coordinates $(s,t)\mapsto z+e^{-2\pi(s+it)}$ the map $u$ is asymptotic to the periodic Reeb orbit $Q=(x,T)$ with sign $\varepsilon$ and exponential $C^0$ decay, in the sense of `IsNondegenerateEnd`. Write $a$ for the symplectization coordinate and $\pi$ for the radial projection to $S$. Then the map
--   $$(\rho,t)\longmapsto\Big(a\big(u(z+\rho e^{-2\pi i t})\big)+\frac{\varepsilon T\log\rho}{2\pi},\ \pi\big(u(z+\rho e^{-2\pi i t})\big)\Big),\qquad 0<\rho\le r,\ t\in\mathbb R,$$
--   agrees with a function $g:\mathbb R\times\mathbb R\to\mathbb R\times\mathbb R^{2n+2}$ that is continuous on $[0,r]\times\mathbb R$.
--
--   Role: in polar coordinates centred at a nondegenerate puncture, the end of the curve, with the linear growth of the $a$-coordinate removed, becomes a continuous function up to the puncture. This gives compact graphs of the ends, which is used to compare ends of different punctured curves uniformly.
--
--   **Formalization Note** $a$ is `aCoord H`, $\pi$ is `proj H`, $z+\rho e^{-2\pi i t}$ is `cwLoop z ρ t`, and the cylindrical coordinates are `cylEndAt z`. The hypothesis is `IsNondegenerateEnd H u (cylEndAt z) Q ε`; continuity of $u$ is `ContinuousOn u (closedBall z r \ {z})`. The conclusion is `∃ g, ContinuousOn g (Icc 0 r ×ˢ univ) ∧ ∀ ρ ∈ Ioc 0 r, ∀ t, g (ρ, t) = (aCoord H (u (cwLoop z ρ t)) + ε * Q.T * Real.log ρ / (2 * π), proj H (u (cwLoop z ρ t)))`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.15 and Section 11

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Set
open scoped Real

/-- A nondegenerate end extends continuously to the puncture in polar coordinates. Let `H` be a
strictly star-shaped level, `u` continuous and nonvanishing on the punctured closed disk of radius
`r > 0` about `z`, and asymptotic along `cylEndAt z` to the orbit `Q` with sign `ε` in the sense of
`IsNondegenerateEnd`. Then the map
`(ρ, t) ↦ (aCoord H (u (cwLoop z ρ t)) + ε T log ρ / (2π), proj H (u (cwLoop z ρ t)))`, `0 < ρ ≤ r`,
agrees with a function that is continuous on `[0, r] × ℝ`. -/
theorem exists_continuousOn_endExtension_of_isNondegenerateEnd {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (closedBall z r \ {z})) (hu0 : ∀ w ∈ closedBall z r \ {z}, u w ≠ 0)
    (Q : ReebOrbit H) (ε : ℝ) (hQ : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ g : ℝ × ℝ → ℝ × V n, ContinuousOn g (Icc 0 r ×ˢ univ) ∧
      ∀ ρ ∈ Ioc 0 r, ∀ t : ℝ, g (ρ, t) =
        (aCoord H (u (cwLoop z ρ t)) + ε * Q.T * Real.log ρ / (2 * π),
          proj H (u (cwLoop z ρ t))) := by
  sorry

end FiniteEnergyPlane
