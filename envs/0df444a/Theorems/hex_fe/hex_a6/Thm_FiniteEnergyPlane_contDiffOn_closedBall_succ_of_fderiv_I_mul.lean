-- Prove2me | Theorems.hex_fe.hex_a6.Thm_FiniteEnergyPlane_contDiffOn_closedBall_succ_of_fderiv_I_mul
-- name    : FiniteEnergyPlane.contDiffOn_closedBall_succ_of_fderiv_I_mul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T21:19:40.340541+00:00
-- url     : https://prove2.me/theorems/fea6012b-f682-401f-baf0-af435007bcd6
-- title:
--   A function on the closed disk whose angular derivative and d-bar extend as C^m functions is C^{m+1}
-- statement:
--   Let $D$ be the closed unit disk, $m\in\mathbb{N}$, and let $v:D\to\mathbb{C}$ be continuous on $D$ and smooth on the open disk. Suppose $U,H$ are $C^m$ on $D$ and, for every $z$ in the open disk,
--   $$Dv(z)(iz)=U(z),\qquad \partial_sv(z)+i\,\partial_tv(z)=H(z).$$
--   Then $v$ is $C^{m+1}$ on $D$.
--
--   Role: recovers full regularity up to the boundary of the disk from the angular derivative and the Cauchy–Riemann expression.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), the residual norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. $Dv$ is `fderiv ℝ v`.
-- source:
--   Elementary calculus (two first-order derivatives determine the differential away from the origin)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `m ∈ ℕ` and let `v` be continuous on the closed unit disk `D` and smooth on the open disk.
If there are `U, H` that are `C^m` on `D` with `Dv(z)(iz) = U(z)` and `∂ₛv(z) + i ∂ₜv(z) = H(z)`
for all `z` in the open disk, then `v` is `C^{m+1}` on `D`. -/
theorem contDiffOn_closedBall_succ_of_fderiv_I_mul (m : ℕ) (v U H : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hv' : ContDiffOn ℝ ∞ v (ball 0 1))
    (hU : ContDiffOn ℝ m U (closedBall 0 1)) (hH : ContDiffOn ℝ m H (closedBall 0 1))
    (hUv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ v z (Complex.I * z) = U z)
    (hHv : ∀ z ∈ ball (0 : ℂ) 1, ds v z + Complex.I * dt v z = H z) :
    ContDiffOn ℝ (m + 1 : ℕ) v (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
