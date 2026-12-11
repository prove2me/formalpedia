-- Prove2me | Theorems.hex_ff.hex_fc.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:24:44.474627+00:00
-- url     : https://prove2.me/theorems/fffc8cf8-8da0-511c-be2f-311f382c5ddb
-- title:
--   Uniform C^m bounds up to the circle for pseudoholomorphic maps with boundary on a spanning disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on the contact planes $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$. Write $D$ for the closed unit disk and $\mathring D$ for the open one.
--
--   Let $e:\mathbb{C}\to S$ be smooth, injective and immersive on the disk $B_\rho(0)$, $\rho>1$, and let $K\subset B_\rho(0)$ be compact with no zero of the characteristic field of $e$ on $K$. Let $U\subseteq\mathbb{C}$ be open. Let $u_k:\mathbb{C}\to\mathbb{R}^4$ be $C^\infty$ on $D\cap U$, $\tilde J$-holomorphic on $\mathring D\cap U$, with $u_k(\partial D\cap U)\subseteq e(K)$. Assume that for every compact $Q\subseteq D\cap U$
--   - there is a compact $K'\subset\mathbb{R}^4\setminus\{0\}$ with $u_k(Q)\subseteq K'$ for all $k$, and
--   - there is $M$ with $|\nabla u_k(z)|\le M$ for all $k$ and all $z\in Q\cap\mathring D$.
--
--   Then for every compact $Q\subseteq D\cap U$ and every $m\ge0$ there is $M_m$ such that $\|D^m_D u_k(z)\|\le M_m$ for all $z\in Q$ and all sufficiently large $k$, where $D^m_D$ is the $m$-th derivative within $D$.
--
--   Here $|\nabla u(z)|=\|D(a\circ u)(z)\|+\|D(\operatorname{pr}\circ u)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: uniform estimates of all derivatives, up to the unit circle, for pseudoholomorphic maps with boundary on a spanning disk, on the part of the disk where the gradients and the values are controlled.
--
--   **Formalization Note** The disk $e$ is `IsEmbeddedDisk H e ρ`; the characteristic field is `charField e`; $D^m_D u$ is `iteratedFDerivWithin ℝ m u (closedBall 0 1)`; $\tilde J$-holomorphic is `JHolomorphic.IsJHolomorphicOn (Jtilde H J)`; $|\nabla u|$ is `gradNorm H u`. $U$ is an arbitrary open set: nothing is assumed about $u_k$ outside $D\cap U$.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, Theorem 2.1

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform `C^m` bounds, up to the unit circle, for `J̃`-holomorphic maps with boundary on `e(K)` and bounded
gradients on part of the disk. Let `e` embed the disk of radius `ρ > 1` into `S`, and let `K ⊆ B_ρ` be compact with
no zero of the characteristic field of `e`. Let `D` be the closed unit disk and `U ⊆ ℂ` open. Let `u k` be `C^∞` on
`D ∩ U`, `J̃`-holomorphic on `D̊ ∩ U`, with the points of the unit circle in `U` mapped into `e(K)`. Assume that
every compact subset of `D ∩ U` is mapped by all `u k` into one compact set not containing `0`, and that on it
`|∇(u k)|` is bounded at the points of the open disk, uniformly in `k`. Then on every compact subset of `D ∩ U`,
each derivative of `u k` within `D` is bounded uniformly in all sufficiently large `k`. -/
theorem exists_bound_iteratedFDerivWithin_disk_inter_open_of_gradNorm_le (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (u : ℕ → ℂ → V 1)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (closedBall 0 1 ∩ U))
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ U) (u k))
    (hb : ∀ k, ∀ z ∈ sphere (0 : ℂ) 1 ∩ U, u k z ∈ e '' K)
    (himg : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ K' : Set (V 1), IsCompact K' ∧ (0 : V 1) ∉ K' ∧ ∀ k, ∀ z ∈ Q, u k z ∈ K')
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U →
      ∃ M : ℝ, ∀ k, ∀ z ∈ Q ∩ ball (0 : ℂ) 1, gradNorm H (u k) z ≤ M) :
    ∀ Q : Set ℂ, IsCompact Q → Q ⊆ closedBall 0 1 ∩ U → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop,
      ∀ z ∈ Q, ‖iteratedFDerivWithin ℝ m (u k) (closedBall 0 1) z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
