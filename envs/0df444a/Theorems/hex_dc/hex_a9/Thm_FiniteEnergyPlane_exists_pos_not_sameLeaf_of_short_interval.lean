-- Prove2me | Theorems.hex_dc.hex_a9.Thm_FiniteEnergyPlane_exists_pos_not_sameLeaf_of_short_interval
-- name    : FiniteEnergyPlane.exists_pos_not_sameLeaf_of_short_interval
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:47:45.559471+00:00
-- url     : https://prove2.me/theorems/dca9111c-4bd3-52e4-8c16-ab7f7f18db88
-- title:
--   Short boundary arcs of normalized pseudoholomorphic disks miss a fixed fraction of the leaves
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$. Let $P=(x,T)$ be a periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $K\subset D\setminus\{z_0\}$ be compact. Here $D$ is the closed unit disk and $\mathring D$ the open one. Let $q_1,q_2,q_3$ be distinct points of the unit circle.
--
--   Then there is $\delta>0$ with the following property. Let $u$ be an embedded $\tilde J$-holomorphic disk whose boundary loop $t\mapsto e(c(t))$ lies in $e(K)$, has winding number $1$ around $e(z_0)$, and has $c(0),c(\tfrac14),c(\tfrac12)$ on the characteristic leaves through $q_1,q_2,q_3$. Then for all $t_0,\theta\in\mathbb{R}$ there is $s\in[0,1-\delta]$ such that the circle point $e^{2\pi i(\theta+s)}$ lies on the characteristic leaf of no point $c(t)$ with $|t-t_0|<\delta$.
--
--   Role: the normalization by three leaves prevents a short piece of the boundary loop of a single disk from meeting almost all characteristic leaves; $\delta$ depends only on $e$, $K$ and $q_1,q_2,q_3$.
--
--   **Formalization Note** The disk data are `IsEmbeddedHoloDisk`, `HasDiskBoundary` and `SameLeaf` of `FiniteEnergyPlane_SpanningDisk`, exactly as in `FiniteEnergyPlane.exists_gradNorm_le_near_boundary`. The unit circle is parametrized as `ccwLoop 1 t` $=e^{2\pi i t}$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Short boundary arcs of normalized disks miss a fixed fraction of the leaves. Let `e` be a special
spanning disk, `K` a compact set of parameters in the closed unit disk not containing `z₀`, and
`q₁, q₂, q₃` three distinct points of the unit circle. There is `δ > 0` such that for every embedded
`J̃`-holomorphic disk `u` whose boundary loop `t ↦ e(c t)` lies in `e(K)`, winds once around `e z₀` and
meets the characteristic leaves through `q₁, q₂, q₃` at `c 0, c (1/4), c (1/2)`, and for all `t₀, θ`,
some circle point `e^{2πi(θ + s)}` with `0 ≤ s ≤ 1 - δ` lies on no leaf through a point `c t` with
`|t - t₀| < δ`. -/
theorem exists_pos_not_sameLeaf_of_short_interval (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ δ > 0, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ → ∀ t₀ θ : ℝ, ∃ s ∈ Icc (0 : ℝ) (1 - δ),
        ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ¬ SameLeaf e (c t) (ccwLoop 1 (θ + s)) := by
  sorry

end FiniteEnergyPlane
