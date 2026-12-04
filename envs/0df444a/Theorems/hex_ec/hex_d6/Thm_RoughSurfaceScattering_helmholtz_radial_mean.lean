-- Prove2me | Theorems.hex_ec.hex_d6.Thm_RoughSurfaceScattering_helmholtz_radial_mean
-- name    : RoughSurfaceScattering.helmholtz_radial_mean
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:38:14.594624+00:00
-- url     : https://prove2.me/theorems/ecd608c4-696e-5dc1-bde0-6e47041f2af8
-- title:
--   Mean-value identity of Helmholtz solutions against small radial kernels
-- statement:
--   For every $k\in\mathbb R$ there is $\delta_0>0$ with the following property. Let $0<\delta\le\delta_0$, and let $h\in C^\infty(\mathbb R)$ satisfy $h\ge0$, $h(s)=0$ for $s\ge\delta^2$, and $\int_{\mathbb R^2}h(|y|^2)\,dy>0$. Then there is a constant $c\ne0$ such that
--   $$\int h(|y|^2)\,w(x-y)\,dy=c\,w(x)$$
--   for every open $V$, every $C^2$ solution $w$ of $\Delta w+k^2w=0$ on $V$, and every $x$ with $\overline B(x,\delta)\subseteq V$.
--
--   This corrects `helmholtz_radial_mean_bump`, which is stated for Mathlib `ContDiffBump`s; those are chosen by `Nonempty.some` and are not provably radial.
--
--   *Proof sketch.*
--   1. **Circle means.** The circle mean $m(s)=\frac1{2\pi}\int_0^{2\pi}w(x+se_\theta)\,d\theta$ solves $m''+s^{-1}m'+k^2m=0$, is regular at $0$, and has $m(0)=w(x)$. Hence $m(s)=J_0(|k|s)\,w(x)$ (Courant–Hilbert).
--   2. **Polar coordinates.** These give $c=\int h(|y|^2)\,J_0(|k||y|)\,dy$.
--   3. **$c\neq0$.** With $\delta_0=1/(|k|+1)$ we have $|k||y|<1$ on the support, so $J_0\ge J_0(1)>0$ there, and $c>0$.
-- source:
--   R. Courant and D. Hilbert, Methods of Mathematical Physics II, Ch. IV, Sec. 3 (mean value theorem for the reduced wave equation: circle means equal J_0(kr)u(x)); G. B. Folland, Introduction to Partial Differential Equations, proof of Thm. 6.33.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_radial_mean (k : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ0 → ∀ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h →
      (∀ s, 0 ≤ h s) → (∀ s, δ ^ 2 ≤ s → h s = 0) → 0 < ∫ y : R2, h (‖y‖ ^ 2) →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V →
        IsHelmholtzOn V k w → ∀ x : R2, Metric.closedBall x δ ⊆ V →
          ∫ y, (h (‖y‖ ^ 2) : ℂ) * w (x - y) = c * w x := by
  sorry

end RoughSurfaceScattering
