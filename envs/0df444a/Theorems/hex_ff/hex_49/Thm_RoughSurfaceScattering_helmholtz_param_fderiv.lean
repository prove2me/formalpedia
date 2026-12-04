-- Prove2me | Theorems.hex_ff.hex_49.Thm_RoughSurfaceScattering_helmholtz_param_fderiv
-- name    : RoughSurfaceScattering.helmholtz_param_fderiv
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:54:09.097056+00:00
-- url     : https://prove2.me/theorems/ff49f746-4b1f-5dd1-83d0-ee453509991f
-- title:
--   Parameter derivatives of Helmholtz solutions solve the Helmholtz equation
-- statement:
--   Let $F:\mathbb R^2\times\mathbb R^2\to\mathbb C$ be $C^3$ near every point of an open set $W$. Suppose $\Delta_xF(x,y)+\kappa F(x,y)=0$ for all $(x,y)\in W$. Then for every $(x,y)\in W$ and $v\in\mathbb R^2$,
--   $$\Delta_x\,\partial_{y,v}F(x,y)+\kappa\,\partial_{y,v}F(x,y)=0.$$
--   *Proof sketch.*
--   1. Since $F$ is $C^3$, the mixed partials commute (Schwarz), so $\Delta_x\partial_{y,v}F=\partial_{y,v}\Delta_xF$ near $(x,y)$.
--   2. The identity $\Delta_xF+\kappa F=0$ holds on the open set $W$, so it can be differentiated in $y$ along $v$, giving $\partial_{y,v}\Delta_xF+\kappa\partial_{y,v}F=0$.
-- source:
--   Standard calculus: symmetry of higher Fréchet derivatives of C^3 functions (Schwarz's theorem), e.g. Mathlib's ContDiffAt.isSymmSndFDerivAt; used in Section 4 of arXiv:2406.06129v2 for the double-layer kernel.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_param_fderiv (F : R2 → R2 → ℂ) (κ : ℂ) (W : Set (R2 × R2)) (hW : IsOpen W)
    (hF : ∀ p ∈ W, ContDiffAt ℝ 3 (fun q : R2 × R2 => F q.1 q.2) p)
    (hH : ∀ p ∈ W, Laplacian.laplacian (fun x' => F x' p.2) p.1 + κ * F p.1 p.2 = 0) :
    ∀ p ∈ W, ∀ v : R2,
      Laplacian.laplacian (fun x' => fderiv ℝ (fun y' => F x' y') p.2 v) p.1 +
        κ * fderiv ℝ (fun y' => F p.1 y') p.2 v = 0 := by
  sorry

end RoughSurfaceScattering
