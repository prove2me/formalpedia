-- Prove2me | Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
-- name    : RoughSurfaceScattering.Gimp_helmholtz_x
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T22:47:49.309017+00:00
-- url     : https://prove2.me/theorems/f5d54f5e-635f-53da-a4ec-9f78b74bdd9c
-- title:
--   The impedance Green's function solves the Helmholtz equation off the diagonal
-- statement:
--   Let $k>0$, $\sigma\in\{1,-1\}$, $a\in\mathbb R$, and $x\ne y$ with $\sigma(x_2-a)>0$ and $\sigma(y_2-a)>0$. Then $\Delta_xG(x,y)+k^2G(x,y)=0$ for $G=G^{\pm(I)}_k(\cdot,\cdot;a)$, and for every $v\in\mathbb R^2$ also $\Delta_x(\partial_{y,v}G)(x,y)+k^2\,\partial_{y,v}G(x,y)=0$.
--
--   *Proof.* $G(x,y)=\Phi_k(x,y)+\Phi_k(x,y'_a)+P^\pm_k(x-y'_a)$ is the Green's function of the impedance half-plane problem (Section 2). Each of $\Phi_k(\cdot,y)$ and $\Phi_k(\cdot,y'_a)$ solves the Helmholtz equation away from its source, and so does $P_k^\pm(\cdot-y'_a)$ in $U_a^\pm$ [42]. Since $G$ is $C^\infty$ off the diagonal (`Gimp_contDiffAt_offdiag`), $\Delta_x$ commutes with $\partial_{y,v}$, which gives the second identity.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 2: impedance Green's function G^{(I)}_k(x, y; a) (2.8) and the bounds (2.6) (from Chandler-Wilde [42] / Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 2: off the diagonal, `G_k^{±(I)}(·, y; a)` and its `y`-derivatives
`∂_{y,v} G(·, y; a)` solve the Helmholtz equation `Δ_x u + k² u = 0` in the half plane `U_a^±`. -/
theorem Gimp_helmholtz_x (k : ℝ) (hk : 0 < k) (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x y : R2)
    (hxy : x ≠ y) (hx : 0 < σ * (x 1 - a)) (hy : 0 < σ * (y 1 - a)) :
    Laplacian.laplacian (fun x' => Gimp k a σ x' y) x + (k : ℂ) ^ 2 * Gimp k a σ x y = 0 ∧
      ∀ v : R2, Laplacian.laplacian (fun x' => fderiv ℝ (fun y' => Gimp k a σ x' y') y v) x +
        (k : ℂ) ^ 2 * fderiv ℝ (fun y' => Gimp k a σ x y') y v = 0 := by
  sorry

end RoughSurfaceScattering
