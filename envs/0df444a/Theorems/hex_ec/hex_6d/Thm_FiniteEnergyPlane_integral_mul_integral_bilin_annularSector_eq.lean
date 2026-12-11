-- Prove2me | Theorems.hex_ec.hex_6d.Thm_FiniteEnergyPlane_integral_mul_integral_bilin_annularSector_eq
-- name    : FiniteEnergyPlane.integral_mul_integral_bilin_annularSector_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T16:01:41.95628+00:00
-- url     : https://prove2.me/theorems/ec6d2e38-5a3e-57fb-b09a-948e0848e2e3
-- title:
--   Green's formula in polar coordinates on an annular sector for the pull-back of an antisymmetric bilinear form
-- statement:
--   Let $F$ be a real Banach space and $\sigma:F\times F\to\mathbb{R}$ a continuous bilinear form with $\sigma(x,y)=-\sigma(y,x)$. Let $0<a\le b$, $\alpha\le\beta$, and $q\in F$. Let $u:\mathbb{C}\to F$ be of class $C^2$ on the open annulus $\{a<|z|<b\}$ and continuous on the closed annulus $\{a\le|z|\le b\}$, and let $Du:\mathbb{C}\to L(\mathbb{C},F)$ be continuous on the closed annulus and equal to the derivative of $u$ on the open annulus. Write $z(r,\theta)=re^{i\theta}$. Then
--   $$\int_a^b r\int_\alpha^\beta \sigma\big(Du(z)1,\,Du(z)i\big)\,d\theta\,dr
--   =\tfrac12\int_\alpha^\beta \sigma\big(u(be^{i\theta})-q,\,Du(be^{i\theta})(ibe^{i\theta})\big)d\theta
--   -\tfrac12\int_\alpha^\beta \sigma\big(u(ae^{i\theta})-q,\,Du(ae^{i\theta})(iae^{i\theta})\big)d\theta$$
--   $$-\tfrac12\int_a^b \sigma\big(u(re^{i\beta})-q,\,Du(re^{i\beta})e^{i\beta}\big)dr
--   +\tfrac12\int_a^b \sigma\big(u(re^{i\alpha})-q,\,Du(re^{i\alpha})e^{i\alpha}\big)dr ,$$
--   where $z=z(r,\theta)$ on the left.
--
--   The left side is the integral of $u^*\sigma$ over the annular sector $\{re^{i\theta}:a<r<b,\ \alpha<\theta<\beta\}$ in polar coordinates, and the right side is one half of the integral of the one-form $\sigma(u-q,du)$ over its positively oriented boundary (outer arc, inner arc reversed, radial side at $\beta$ reversed, radial side at $\alpha$). Only continuity of $u$ and $Du$ up to the boundary is required, so it applies to maps that are smooth only up to the unit circle, for instance with $\sigma=\omega_0$ to compare the symplectic area of a disk map over a sector with the action of its boundary.
--
--   **Formalization Note.** $\sigma$ is `σ : F →L[ℝ] F →L[ℝ] ℝ`, the derivative is given as a separate function `Du` with `fderiv ℝ u z = Du z` on the open annulus, and $re^{i\theta}$ is `circleMap 0 r θ`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real Interval

/-- Polar-coordinate Green formula on an annular sector `a ≤ r ≤ b`, `α ≤ θ ≤ β` for the pull-back of an
antisymmetric bilinear form `σ` by a map `u` that is `C²` on the open annulus `a < ‖z‖ < b`, with
derivative `Du` continuous up to the closed annulus (and `u` continuous there). The weighted area integral
`∫ r ∫ θ, r σ(∂ₛu, ∂ₜu)` equals one half of the integral of `σ(u - q, du)` over the positively oriented
boundary of the sector: outer arc, minus inner arc, minus the radial side at `β`, plus the radial side
at `α`. -/
theorem integral_mul_integral_bilin_annularSector_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hαβ : α ≤ β)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hDu : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → fderiv ℝ u z = Du z)
    (huc : ContinuousOn u {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (hDc : ContinuousOn Du {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) (q : F) :
    ∫ r in a..b, r * ∫ θ in α..β,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 b θ) - q)
          (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 a θ) - q)
          (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) -
        (1 / 2) * (∫ r in a..b, σ (u (circleMap 0 r β) - q) (Du (circleMap 0 r β) (circleMap 0 1 β))) +
        (1 / 2) * ∫ r in a..b, σ (u (circleMap 0 r α) - q) (Du (circleMap 0 r α) (circleMap 0 1 α)) := by
  sorry

end FiniteEnergyPlane
