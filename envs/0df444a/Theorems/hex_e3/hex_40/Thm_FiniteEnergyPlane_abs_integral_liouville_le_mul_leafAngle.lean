-- Prove2me | Theorems.hex_e3.hex_40.Thm_FiniteEnergyPlane_abs_integral_liouville_le_mul_leafAngle
-- name    : FiniteEnergyPlane.abs_integral_liouville_le_mul_leafAngle
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T10:37:43.15394+00:00
-- url     : https://prove2.me/theorems/e340443c-1029-55af-a16a-fe0a2826acaf
-- title:
--   The action of a curve transverse to the characteristic foliation of a disk is bounded by the angle swept by the exit points of the leaves it crosses
-- statement:
--   Let $e:\mathbb{C}\to\mathbb{R}^4$ be smooth and let $V$ be its characteristic field on the parameter plane, defined by $(ds\wedge dt)(V,\cdot)=e^*\lambda_0$, where $\lambda_0$ is the Liouville form. Assume that $V(z_0)=0$ for some $z_0$ in the open unit disk, that every characteristic leaf of the closed unit disk $D$ issues from $z_0$ and reaches the unit circle, and that $e^*\lambda_0(iz)>0$ at every point $z$ of the unit circle. Let $E:\mathbb{C}\to\mathbb{C}$ be the identity on the unit circle and constant along characteristic leaves (so $E(z)$ is the point where the leaf through $z\in D\setminus\{z_0\}$ reaches the unit circle), and let $K\subset D\setminus\{z_0\}$ be compact.
--
--   Then there is a constant $C$ with the following property. Let $c:\mathbb{R}\to\mathbb{C}$ be a $C^1$ curve with $c([a,b])\subset K$ that is transverse to the characteristic foliation on $[a,b]$, i.e. $e^*\lambda_0(c'(t))\neq0$, and let $L$ be continuous on $[a,b]$ with $E(c(t))=e^{2\pi iL(t)}$. Then
--   $$\Big|\int_a^b e^*\lambda_0\big(c'(t)\big)\,dt\Big|\le C\,|L(b)-L(a)|.$$
--
--   So a transverse arc in $K$ whose leaves exit the disk along a short arc of the unit circle has small action. This is used to relate the $d\lambda$-energy of a pseudoholomorphic disk with boundary on $e(K)$ near a boundary point to the measure of the leaves its boundary meets there.
--
--   **Formalization Note.** $e^*\lambda_0(w)$ at $z$ is `liouville (e z) (fderiv ℝ e z w)`; the hypotheses on $e$ are those of `FiniteEnergyPlane.exists_leafExitMap` (`charField`, `LeavesRadiateFrom`). $E$ is assumed to be the identity on `sphere 0 1` and to satisfy `E p = E q` whenever `SameLeaf e p q` with `p ∈ closedBall 0 1 \ {z₀}`. The unit-circle point is `ccwLoop 1 (L t)`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

/-- The action of a transverse curve is controlled by the angle swept by the exit points of the leaves it
crosses. Let `e : ℂ → V 1` be smooth, with characteristic field vanishing at `z₀` in the open unit disk,
every leaf of the closed unit disk issuing from `z₀` and reaching the unit circle, and `e*λ₀(i z) > 0` on
the unit circle. Let `E : ℂ → ℂ` be the identity on the unit circle and constant along characteristic
leaves, and let `K` be a compact subset of the closed unit disk not containing `z₀`. There is a constant
`C` such that for every `C¹` curve `c` that maps `[a, b]` into `K` transversally to the characteristic
field (`e*λ₀(c') ≠ 0`), and every continuous `L` on `[a, b]` with `E(c t) = e^{2πi L(t)}`, the action
`∫_a^b e*λ₀(c'(t)) dt` is at most `C |L b - L a|` in absolute value. -/
theorem abs_integral_liouville_le_mul_leafAngle (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (E : ℂ → ℂ) (hE₁ : ∀ z ∈ sphere (0 : ℂ) 1, E z = z)
    (hEL : ∀ p q : ℂ, p ∈ closedBall (0 : ℂ) 1 → p ≠ z₀ → SameLeaf e p q → E p = E q)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K) :
    ∃ C : ℝ, ∀ (c : ℝ → ℂ) (L : ℝ → ℝ) (a b : ℝ), a ≤ b → ContDiff ℝ 1 c →
      (∀ t ∈ Icc a b, c t ∈ K) →
      (∀ t ∈ Icc a b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
      ContinuousOn L (Icc a b) → (∀ t ∈ Icc a b, E (c t) = ccwLoop 1 (L t)) →
      |∫ t in a..b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))| ≤ C * |L b - L a| := by
  sorry

end FiniteEnergyPlane
