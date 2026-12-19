-- Prove2me | Theorems.hex_fc.hex_4b.Thm_FiniteEnergyPlane_expDecayCInfty_prodMk
-- name    : FiniteEnergyPlane.expDecayCInfty_prodMk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T07:09:07.970646+00:00
-- url     : https://prove2.me/theorems/fc4bea56-57f4-5b5d-82c3-0b1005798f0e
-- title:
--   Pairs of exponentially decaying maps decay
-- statement:
--   Let $F,G$ be real normed spaces and $f_1:\mathbb R^2\to F$, $f_2:\mathbb R^2\to G$ maps that decay like $e^{-bs}$ in $C^\infty$. Then $(s,t)\mapsto(f_1(s,t),f_2(s,t))\in F\times G$ decays like $e^{-bs}$ in $C^\infty$.
--
--   Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`).
--
--   Role: a closure property of exponential decay at cylindrical ends. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: no completeness or finite-dimensionality is assumed, and $b$ may be any real number.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open scoped ContDiff

/-- If `f₁ : ℝ × ℝ → F` and `f₂ : ℝ × ℝ → G` decay like `e^{-bs}` in `C^∞`, uniformly in `t`, then so
does `p ↦ (f₁ p, f₂ p)`. -/
theorem expDecayCInfty_prodMk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ : ℝ × ℝ → F} {f₂ : ℝ × ℝ → G} {b : ℝ}
    (h₁ : ExpDecayCInfty f₁ b) (h₂ : ExpDecayCInfty f₂ b) :
    ExpDecayCInfty (fun p : ℝ × ℝ => (f₁ p, f₂ p)) b := by
  sorry

end FiniteEnergyPlane
