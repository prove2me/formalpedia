-- Prove2me | Theorems.hex_df.hex_05.Thm_Helfgott_Gr_rotation_bound_book
-- name    : Helfgott.Gr_rotation_bound_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T12:01:27.166607+00:00
-- url     : https://prove2.me/theorems/df051fdb-cbd4-5866-9c66-391b99ca2ff6
-- title:
--   Rotation bound for the twisted Gaussian Mellin transform
-- statement:
--   For $\sigma>-2$, $|\theta|<\pi/4$ and $\theta\,\Im s\ge0$, the unrotated Gaussian Mellin integral satisfies \[\Big|\int_0^\infty r^{s+1}e^{-r^2/2}e(\delta r)dr\Big|\le e^{-|\theta||\Im s|}\int_0^\infty r^{\sigma+1}e^{-\frac{\cos2\theta}{2}r^2+2\pi|\delta||\sin\theta|r}dr.\] The rotated integral is independent of $\theta$ because its $\theta$-derivative is $i\,\partial_r(r\cdot\text{integrand})$, whose integral over $(0,\infty)$ vanishes.
-- source:
--   TernaryGoldbach.Explicit.MellinRotate.norm_Gr_le

import Mathlib
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace Helfgott

theorem Gr_rotation_bound_book (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r)  := by sorry

end Helfgott
