-- Prove2me | Theorems.hex_de.hex_7d.Thm_RoughSurfaceScattering_lower_ansatz_strip_grad
-- name    : RoughSurfaceScattering.lower_ansatz_strip_grad
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:25:59.225819+00:00
-- url     : https://prove2.me/theorems/de7dc624-8230-566c-8400-6f3d216a79d1
-- title:
--   Bounded continuous extension of the gradient of the lower ansatz to the strip
-- statement:
--   Same setting as `lower_ansatz_strip_value`. There is $Du$, continuous and bounded on $\overline{D^-}\setminus U_h^-$, such that $Du(x)=\nabla\big(\mu^{-1}(\mathcal D\varphi+\mathcal S\psi)\big)(x)$ for every $x\in D^-$ with $x_2>h$.
--   *Proof sketch.*
--   1. In $D^-$ the gradient is bounded, by kernel decay and the uniform local estimates.
--   2. For $\varphi\in C^{1,\alpha}$ and $\psi\in C^{0,\alpha}$ on a $C^{1,1}$ curve, the gradients of both layers extend continuously from $D^-$ to $\Gamma$ (Colton–Kress Thms 3.2–3.3).
--   3. Define $Du$ on $\Gamma$ as this limit.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the lower ansatz u_- = mu^{-1}(D+S) in D^- belongs to BC^1 of the strip, by [42, Lemma 4.1] / [DTS03]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (layer potentials with Hölder densities are C^1 up to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_ansatz_strip_grad (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ∃ Dum : R2 → (R2 →L[ℝ] ℂ), ContinuousOn Dum (stripMinus f h) ∧
      (∃ C : ℝ, ∀ x ∈ stripMinus f h, ‖Dum x‖ ≤ C) ∧
      ∀ x ∈ Dminus f, h < x 1 →
        Dum x = fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
          singleLayer f km hp (-1) ψ y)) x := by
  sorry

end RoughSurfaceScattering
