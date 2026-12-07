-- Prove2me | Theorems.hex_f5.hex_b6.Thm_RoughSurfaceScattering_doubleLayer_bc1_bound_lower
-- name    : RoughSurfaceScattering.doubleLayer_bc1_bound_lower
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:18:22.605654+00:00
-- url     : https://prove2.me/theorems/f5b62942-1650-5f3e-a2fa-60828a5c91a1
-- title:
--   Uniform C^1 bound of the lower impedance double layer by the C^{1,alpha} norm
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $\sup f<h_+$, and let $D_0\subseteq D^-$ be bounded and open. There is $C$ such that for every $\varphi\in BC^{1,\alpha}(\Gamma)$ and $x\in D_0$,
--   $$|\mathcal D\varphi(x)|+|\nabla\mathcal D\varphi(x)|\le C\|\varphi\|_{1,\alpha,\Gamma},$$
--   where $\mathcal D$ uses $G_k^{-(I)}(\cdot,\cdot;h_+)$.
--   *Proof sketch.*
--   1. Far from $D_0$ (outside a fixed neighbourhood of the bounded set $D_0$), the kernel and its $x$-gradient decay like $(1+|t|)^{-3/2}$, giving a bound by $C\|\varphi\|_\infty$.
--   2. On the bounded part of $\Gamma$ near $D_0$, use the classical $C^{1,\alpha}$ estimates of the double layer up to the boundary (Colton–Kress Thm 3.3, Kress Thm 7.5). Here $\nabla\mathcal D\varphi$ is expressed through tangential derivatives of $\varphi$ (Maue-type identity), giving a bound by $C\|\varphi\|_{1,\alpha}$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3 (BC^1 bounds of layer potentials with Hölder densities, uniformly up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 and Kress, Linear Integral Equations, Thm. 7.5 (Hölder estimates of layer potentials up to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem doubleLayer_bc1_bound_lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
      ‖doubleLayer f k hp (-1) φ x‖ ≤ C * holderNorm1 f α φ ∧
      ‖fderiv ℝ (fun y => doubleLayer f k hp (-1) φ y) x‖ ≤ C * holderNorm1 f α φ := by
  sorry

end RoughSurfaceScattering
