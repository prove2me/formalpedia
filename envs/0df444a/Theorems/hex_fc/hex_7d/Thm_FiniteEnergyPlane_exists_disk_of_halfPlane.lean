-- Prove2me | Theorems.hex_fc.hex_7d.Thm_FiniteEnergyPlane_exists_disk_of_halfPlane
-- name    : FiniteEnergyPlane.exists_disk_of_halfPlane
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:47:48.797464+00:00
-- url     : https://prove2.me/theorems/fc7db20e-8598-5214-bd5a-7bb85a792fae
-- title:
--   A finite-energy pseudoholomorphic half-plane with boundary on a spanning disk closes up to a disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$.
--
--   Let $e:\mathbb{C}\to\mathbb{R}^4$ embed the disk of radius $\rho>1$ into $S$, and let $K\subset\{|z|<\rho\}$ be compact and free of zeros of the characteristic field of $e$. Let $w$ be smooth and nonvanishing on the closed upper half-plane $\bar{\mathbb{H}}$, $\tilde J$-holomorphic on $\mathbb{H}$ with finite Hofer energy $E(w;\mathbb{H})<\infty$, nonconstant on $\mathbb{H}$, and with $w(x)\in e(K)$ for all real $x$.
--
--   Then there is $v$ on the closed unit disk $\bar D$ with
--   1. $v$ smooth and nonvanishing on $\bar D$, $\tilde J$-holomorphic on $D$, nonconstant on $D$;
--   2. $v(\partial D)\subset e(K)$;
--   3. $w(x)=v\big(e^{2\pi i(1/2+\arctan(x)/\pi)}\big)$ for every real $x$.
--
--   Role: the point at infinity of a finite-energy half-plane with boundary on the spanning disk is removable, so its boundary values are those of a smooth disk on the circle minus one point.
--
--   **Formalization Note** Energy is `energy H {z | 0 < z.im} w < ⊤`; item 3 is `w x = v (ccwLoop 1 (1 / 2 + Real.arctan x / π))`; nonconstancy on $D$ is the existence of two points of the open disk with different values.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), proof of Theorem 2.1; H. Hofer, Invent. Math. 114 (1993), Theorem 32

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- A finite-energy pseudoholomorphic half-plane with boundary on a disk in `S` closes up to a disk. Let `e`
embed a disk of radius `ρ > 1` into `S`, and `K ⊆ ball 0 ρ` be compact without zeros of the characteristic
field. Let `w` be smooth and nonvanishing on the closed upper half-plane, `J̃`-holomorphic with finite
energy in the open half-plane, nonconstant there, with `w x ∈ e(K)` for real `x`. Then there is a map `v`,
smooth and nonvanishing on the closed unit disk, `J̃`-holomorphic and nonconstant inside, with
`v(∂D) ⊆ e(K)` and `w x = v(e^{2πi(1/2 + arctan x/π)})` for every real `x`. -/
theorem exists_disk_of_halfPlane (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw0 : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hb : ∀ x : ℝ, w x ∈ e '' K)
    (hnc : ∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v ∧
      (∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K) ∧
      (∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, v z₁ ≠ v z₂) ∧
      ∀ x : ℝ, w x = v (ccwLoop 1 (1 / 2 + Real.arctan x / π)) := by
  sorry

end FiniteEnergyPlane
