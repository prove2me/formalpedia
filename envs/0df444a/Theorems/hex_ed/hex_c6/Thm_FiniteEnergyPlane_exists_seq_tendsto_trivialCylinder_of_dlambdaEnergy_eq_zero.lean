-- Prove2me | Theorems.hex_ed.hex_c6.Thm_FiniteEnergyPlane_exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero
-- name    : FiniteEnergyPlane.exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero
-- status  : Open
-- author  : @Mazecto
-- created : 2026-12-05T10:13:00.323981+00:00
-- url     : https://prove2.me/theorems/edc6e701-7f7a-5c3d-90f0-d66c53c2547c
-- title:
--   Disks converging to a zero-energy punctured disk yield disks converging to the trivial half-cylinder
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ and contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with induced almost complex structure $\tilde J$ on $\mathbb{R}\times S$. Let $P=(x,T)$ be a prime periodic Reeb orbit and $e$ a special spanning disk for $P$ with singular point $e(z_0)$. Let $(u_n)$ be embedded $\tilde J$-holomorphic disks with boundary loops in $e(\mathring D)$ of winding number $1$ around $e(z_0)$, disjoint from $\mathbb{R}\times x(\mathbb{R})$. Let $\Gamma\subset\mathring D$ be finite and $v$ a finite-energy $\tilde J$-holomorphic disk on $D\setminus\Gamma$ with boundary loop in $e(D)$ of winding number $1$ around $e(z_0)$, such that $u_n\to v$ in $C^\infty_{loc}(D\setminus\Gamma)$, every point of $\Gamma$ is a negative nondegenerate puncture of $v$, and
--   $$\int_{D\setminus\Gamma} v^*d\lambda=0 .$$
--   Then there is a sequence $(w_n)$ of embedded $\tilde J$-holomorphic disks with boundary loops in $e(\mathring D)$ of winding number $1$ around $e(z_0)$, disjoint from $\mathbb{R}\times x(\mathbb{R})$, with
--   $$w_n\to F_P\quad\text{in }C^\infty_{loc}(D\setminus\{0\}),\qquad F_P(e^{2\pi(s+it)})=(Ts,\,x(Tt))\in\mathbb{R}\times S .$$
--
--   $D$ is the closed unit disk and $\mathring D$ the open one. The convergence is up to the boundary of $D$.
--
--   Role: this identifies the end of a family of embedded disks whose limit carries no $d\lambda$-energy with the trivial half-cylinder over $P$, in a fixed parametrization.
--
--   **Formalization Note** $F_P$ is `trivialCylinder P`, in the coordinates $y=e^{2a}x$. The disks are `IsEmbeddedHoloDisk` and `IsDiskCurve` of `FiniteEnergyPlane_SpanningDisk`; convergence is `TendstoCInftyLocWithin`, derivatives taken within the closed disk. A negative nondegenerate puncture at $z$ is `IsNondegenerateEnd H v (cylEndAt z) Q (-1)` for some periodic orbit $Q$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterization of the tight 3-sphere II, Comm. Pure Appl. Math. 52 (1999), 1139–1177, Lemmas 3.4 and 3.5; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Theorem 3.7

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999, tight 3-sphere II), Lemmas 3.4 and 3.5; Hryniewicz (2014), Theorem 3.7.
Let `e` be a special spanning disk for the prime orbit `P`. Let `u n` be embedded `J̃`-holomorphic disks with
boundary loops in `e` of the open unit disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`, which
converge in `C^∞_loc` on the closed disk minus a finite set `Γ` to a punctured `J̃`-holomorphic disk `v` with
boundary loop in `e` of the closed disk winding once around `e z₀`. Suppose every point of `Γ` is a negative
nondegenerate puncture of `v` and `∫ v*dλ = 0`. Then there is a sequence of embedded `J̃`-holomorphic disks with
boundary loops in `e` of the open disk, winding once around `e z₀` and disjoint from `ℝ × x(ℝ)`, that converges
in `C^∞_loc` on the closed disk minus `0` to the trivial half-cylinder `trivialCylinder P` over `P`. -/
theorem exists_seq_tendsto_trivialCylinder_of_dlambdaEnergy_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (hP : P.IsPrime) (e : ℂ → V 1) (z₀ : ℂ)
    (he : IsSpecialSpanningDisk H P e z₀)
    (u : ℕ → ℂ → V 1) (hu : ∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (u n))
    (hdis : ∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (u n z) ∉ Set.range P.x)
    (Γ : Finset ℂ) (v : ℂ → V 1) (hv : IsDiskCurve H J e z₀ (closedBall 0 1) Γ v)
    (hconv : TendstoCInftyLocWithin u v (closedBall 0 1) Γ)
    (hends : ∀ z ∈ Γ, ∃ Q : ReebOrbit H, IsNondegenerateEnd H v (cylEndAt z) Q (-1))
    (hzero : dlambdaEnergy H (ball 0 1 \ Γ) v = 0) :
    ∃ w : ℕ → ℂ → V 1, (∀ n, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) (w n)) ∧
      (∀ n, ∀ z ∈ closedBall (0 : ℂ) 1, proj H (w n z) ∉ Set.range P.x) ∧
      TendstoCInftyLocWithin w (trivialCylinder P) (closedBall 0 1) {0} := by
  sorry

end FiniteEnergyPlane
