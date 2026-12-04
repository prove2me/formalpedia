-- Prove2me | Theorems.hex_dc.hex_19.Thm_RoughSurfaceScattering_helmholtz_circle_mean
-- name    : RoughSurfaceScattering.helmholtz_circle_mean
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:50:31.230484+00:00
-- url     : https://prove2.me/theorems/dc19e16b-e4b5-55c7-ab06-67b6f9361774
-- title:
--   Circle means of Helmholtz solutions are a universal radial profile times the centre value
-- statement:
--   For every $k\in\mathbb R$ there is a continuous function $J:\mathbb R\to\mathbb C$ with $J(0)=1$ with the following property. If $V\subseteq\mathbb R^2$ is open, $w\in C^2(V)$ solves $\Delta w+k^2w=0$ in $V$, $s\ge0$, and $\overline B(x,s)\subseteq V$, then
--   $$\int_0^{2\pi}w\big(x+s(\cos\theta,\sin\theta)\big)\,d\theta=2\pi\,J(s)\,w(x).$$
--   One may take $J(s)=J_0(ks)$, the Bessel function of order $0$.
--
--   *Proof sketch.* Let $M(s)=\frac1{2\pi}\int_0^{2\pi}w(x+se_\theta)\,d\theta$.
--   1. Differentiating under the integral and applying the divergence theorem on $B(x,s)$ gives
--   $$M'(s)=\frac1{2\pi s}\int_{B(x,s)}\Delta w=-\frac{k^2}{2\pi s}\int_{B(x,s)}w,$$
--      so $(sM')'=-k^2sM$. That is, $M''+s^{-1}M'+k^2M=0$ on the interval where the closed disc lies in $V$.
--   2. $M$ is $C^1$ up to $s=0$, with $M(0)=w(x)$ and $M'(0)=0$.
--   3. The only solutions of Bessel's equation of order $0$ that are bounded at $0$ are multiples of $J_0(ks)$, so $M(s)=J_0(ks)\,w(x)$.
--   4. $J_0$ is entire, so $J$ is continuous and $J(0)=1$.
-- source:
--   R. Courant and D. Hilbert, Methods of Mathematical Physics II, Ch. IV, Sec. 3 (the mean value theorem for the reduced wave equation: the spherical mean of a solution equals J_0(kr) times its centre value in two dimensions); F. John, Plane Waves and Spherical Means, Ch. I.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_circle_mean (k : ℝ) :
    ∃ J : ℝ → ℂ, Continuous J ∧ J 0 = 1 ∧
      ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V → IsHelmholtzOn V k w →
        ∀ (x : R2) (s : ℝ), 0 ≤ s → Metric.closedBall x s ⊆ V →
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w (x + pt (s * Real.cos θ) (s * Real.sin θ)) =
            2 * Real.pi * J s * w x := by
  sorry

end RoughSurfaceScattering
