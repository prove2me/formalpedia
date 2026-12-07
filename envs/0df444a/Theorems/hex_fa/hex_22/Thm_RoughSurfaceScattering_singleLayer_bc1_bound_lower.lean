-- Prove2me | Theorems.hex_fa.hex_22.Thm_RoughSurfaceScattering_singleLayer_bc1_bound_lower
-- name    : RoughSurfaceScattering.singleLayer_bc1_bound_lower
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:18:21.160452+00:00
-- url     : https://prove2.me/theorems/fa22f15c-26c8-5485-bae1-4fa284be4155
-- title:
--   Uniform C^1 bound of the lower impedance single layer by the C^{0,alpha} norm
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $\sup f<h_+$, and let $D_0\subseteq D^-$ be bounded and open. There is $C$ such that for every $\psi\in BC^{0,\alpha}(\Gamma)$ and $x\in D_0$,
--   $$|\mathcal S\psi(x)|+|\nabla\mathcal S\psi(x)|\le C\|\psi\|_{0,\alpha,\Gamma},$$
--   where $\mathcal S$ uses $G_k^{-(I)}(\cdot,\cdot;h_+)$.
--   *Proof sketch.* The far part is bounded by kernel decay times $\|\psi\|_\infty$. Near $D_0$, the gradient of the single layer with Hölder density is uniformly Hölder up to the boundary, with norm $\le C\|\psi\|_{0,\alpha}$ (Colton–Kress Thm 3.3, Kress Thm 7.5).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3 (BC^1 bounds of layer potentials with Hölder densities, uniformly up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 and Kress, Linear Integral Equations, Thm. 7.5 (Hölder estimates of layer potentials up to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem singleLayer_bc1_bound_lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
      ‖singleLayer f k hp (-1) ψ x‖ ≤ C * holderNorm0 f α ψ ∧
      ‖fderiv ℝ (fun y => singleLayer f k hp (-1) ψ y) x‖ ≤ C * holderNorm0 f α ψ := by
  sorry

end RoughSurfaceScattering
