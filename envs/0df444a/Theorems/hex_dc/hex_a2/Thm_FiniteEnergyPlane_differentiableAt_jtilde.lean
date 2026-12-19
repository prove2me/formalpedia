-- Prove2me | Theorems.hex_dc.hex_a2.Thm_FiniteEnergyPlane_differentiableAt_jtilde
-- name    : FiniteEnergyPlane.differentiableAt_jtilde
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:57:50.935149+00:00
-- url     : https://prove2.me/theorems/dca28da6-5aac-5e0b-9ebc-13c86719f814
-- title:
--   Differentiability of the symplectization almost complex structure at a point
-- statement:
--   Let $H:\mathbb{R}^4\to\mathbb{R}$ define a strictly star-shaped level $S=H^{-1}(1)$, $\mathrm{proj}_H$ the radial projection to $S$, and for a field $J$ of endomorphisms of $\mathbb{R}^4$ let $\tilde J_J$ (`Jtilde H J`) be the associated almost complex structure on $\mathbb{R}^4\setminus\{0\}$. If $y\neq0$ and $J$ is differentiable at $\mathrm{proj}_H(y)$, then $\tilde J_J$ is differentiable at $y$.
--
--   Role: pointwise regularity of $\tilde J_J$ for fields $J$ that are only differentiable at one point of $S$ (compare `FiniteEnergyPlane.contDiffOn_jtilde_of_contDiff` for smooth $J$). Used for the estimates on the zero section of graph charts in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the level is `IsStrictlyStarShapedLevel H` on `V 1`, the projection is `proj H`, and differentiability is `DifferentiableAt ℝ`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- The symplectization structure `Jtilde H J` is differentiable at every `y ≠ 0` at whose radial
projection `proj H y` the field `J` is differentiable. -/
theorem differentiableAt_jtilde (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y := by
  sorry

end FiniteEnergyPlane
