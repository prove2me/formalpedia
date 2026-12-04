-- Prove2me | Theorems.hex_e5.hex_1a.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T19:04:55.208617+00:00
-- url     : https://prove2.me/theorems/e51a7007-bbbd-55fb-9a2a-0b918202bc34
-- title:
--   Uniform interior derivative bounds for pseudoholomorphic half-disks with bounded gradient
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level with contact planes $\xi$, and $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, with associated almost complex structure $\tilde J$ on $\mathbb{R}^{2n+2}\setminus\{0\}$.
--
--   Let $R_k\to\infty$, and for each $k$ let $v_k$ be smooth and nonvanishing on the closed half-disk $\{\operatorname{Im}z\ge0,\ |z|<R_k\}$ and $\tilde J$-holomorphic on its interior, with
--   $$v_k(x)\in S\ \ (x\in\mathbb{R},\ |x|<R_k),\qquad |\nabla v_k|\le 2\ \text{ on the interior}.$$
--   Then every point $z_0$ with $\operatorname{Im}z_0>0$ has a radius $\delta>0$ such that for every $m\ge0$ there is $M$ with
--   $$\|D^m v_k(z)\|\le M\qquad (|z-z_0|<\delta)$$
--   for all sufficiently large $k$, the derivatives being taken within the closed upper half-plane $\overline{\mathbb{H}}$.
--
--   Here $|\nabla v(z)|=\|D(a\circ v)(z)\|+\|D(\operatorname{pr}\circ v)(z)\|$, where $a$ is the $\mathbb{R}$-coordinate of the symplectization and $\operatorname{pr}$ the radial projection onto $S$.
--
--   Role: interior part of uniform higher-derivative bounds for $\tilde J$-holomorphic half-disks with bounded gradient.
--
--   **Formalization Note** $|\nabla v|$ is `gradNorm H v`, used at interior points only. Derivatives are `iteratedFDerivWithin ℝ m (v k) {z | 0 ≤ z.im}`, and "for all sufficiently large $k$" is `∀ᶠ k in atTop`.
-- source:
--   Toward H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Section 3.3, proof of Theorem 32

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Uniform local `C^m` bounds at interior points for `J̃`-holomorphic half-disks of growing radius with
bounded gradient. Let `S = H⁻¹(1)` be a strictly star-shaped level with a compatible complex structure `J`
on `ξ`, and `J̃` the associated almost complex structure on `ℝ^{2n+2} \ {0}`. Let `R k → ∞` and let `v k` be
`C^∞` and nonvanishing on the closed half-disk `{0 ≤ Im z, |z| < R k}`, `J̃`-holomorphic on its interior,
with real boundary points mapped into `S` and `|∇v k| ≤ 2` on the interior. Then every point `z₀` of the
open upper half-plane has a neighbourhood `B(z₀, δ)` on which, for each `m`, the `m`-th derivative of `v k`
within the closed upper half-plane is bounded uniformly in all sufficiently large `k`. -/
theorem exists_bound_iteratedFDerivWithin_ball_of_gradNorm_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (v : ℕ → ℂ → V n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hv : ∀ k, ContDiffOn ℝ ∞ (v k) {z | 0 ≤ z.im ∧ ‖z‖ < R k})
    (hv₀ : ∀ k, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R k → v k z ≠ 0)
    (hhol : ∀ k, JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im ∧ ‖z‖ < R k} (v k))
    (hb : ∀ k, ∀ x : ℝ, |x| < R k → v k x ∈ energySurface H)
    (hgrad : ∀ k, ∀ z : ℂ, 0 < z.im → ‖z‖ < R k → gradNorm H (v k) z ≤ 2)
    (z₀ : ℂ) (hz₀ : 0 < z₀.im) :
    ∃ δ > 0, ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball z₀ δ,
      ‖iteratedFDerivWithin ℝ m (v k) {z : ℂ | 0 ≤ z.im} z‖ ≤ M := by
  sorry

end FiniteEnergyPlane
