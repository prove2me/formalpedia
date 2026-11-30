-- Prove2me | Theorems.hex_e9.hex_3e.Thm_FiniteEnergyPlane_disk_riemannHilbert_eLpNorm_le
-- name    : FiniteEnergyPlane.disk_riemannHilbert_eLpNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:21:10.763185+00:00
-- url     : https://prove2.me/theorems/e93e05de-46ca-57e8-855e-3f7623a579f8
-- title:
--   Uniform $L^p$ bound for the disk boundary value problem in terms of the equation and the values at $k$ interior points and at $1$
-- statement:
--   Let $D$ be the closed unit disk, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, and $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ a smooth $1$-periodic loop of winding number $k\ge0$. Let $z_1,\dots,z_k$ be distinct points of the open disk and $p>2$. All $L^p$ norms below are taken over the open disk. There is a constant $C$ such that for every $\tau\in[0,1]$ and every smooth $w:D\to\mathbb{C}$ with $w(e^{2\pi it})\in\mathbb{R}\,\varphi(t)$ for all $t$,
--   $$\|w\|_{L^p}\le C\Big(\big\|\partial_sw+i\,\partial_tw+\tau A\,w\big\|_{L^p}+\sum_{j=1}^k|w(z_j)|+|w(1)|\Big).$$
--
--   Role: an a priori estimate for the Cauchy–Riemann operator with boundary values in a loop of real lines of winding $k$, normalized at $k$ interior points and one boundary point, uniform along the segment of zeroth-order terms $\tau A$, $\tau\in[0,1]$.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn` on the closed ball, $\partial_s,\partial_t$ are `ds`, `dt`, the winding number is `HasLoopWind`, the points are an injective `z : Fin k → ℂ` into the open ball, $e^{2\pi it}$ is `ccwLoop 1 t` (so $1$ is `ccwLoop 1 0`), and $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` for the Lebesgue measure restricted to the open ball.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0`, `A` a smooth real-linear
zeroth-order term on the closed unit disk `D`, `z₁, …, z_k` distinct points of the open disk and
`p > 2`. There is a constant `C` such that for all `τ ∈ [0, 1]` and every smooth `w` on `D` with
`w(e^{2πit}) ∈ ℝ φ(t)`,
`‖w‖_{L^p} ≤ C (‖∂ₛw + i ∂ₜw + τ A w‖_{L^p} + Σⱼ |w(z_j)| + |w(1)|)`, norms on the open disk. -/
theorem disk_riemannHilbert_eLpNorm_le (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • φ t) →
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        C * (eLpNorm (fun ζ => ds w ζ + Complex.I * dt w ζ + τ • A ζ (w ζ)) (ENNReal.ofReal p)
            (volume.restrict (ball 0 1)) + ∑ j, ‖w (z j)‖ₑ + ‖w (ccwLoop 1 0)‖ₑ) := by
  sorry

end FiniteEnergyPlane
