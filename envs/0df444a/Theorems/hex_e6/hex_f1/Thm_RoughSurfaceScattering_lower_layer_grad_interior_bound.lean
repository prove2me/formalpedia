-- Prove2me | Theorems.hex_e6.hex_f1.Thm_RoughSurfaceScattering_lower_layer_grad_interior_bound
-- name    : RoughSurfaceScattering.lower_layer_grad_interior_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:03:07.706494+00:00
-- url     : https://prove2.me/theorems/e6f14690-4180-5b3e-b506-034845b79f52
-- title:
--   Boundedness of the gradient of the lower layer potentials in the strip below Gamma
-- statement:
--   Under the hypotheses above, let $h<\inf f$. Then $\nabla(\mu^{-1}(\mathcal D\varphi+\mathcal S\psi))$ is bounded on $\{x\in D^-: x_2\ge h\}$.
--   *Proof sketch.* As in the upper case: kernel decay for the far part, and uniform local $C^{1,\alpha}$ estimates for the near part.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.2-3.3 (gradients of layer potentials extend continuously to the boundary); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_layer_grad_interior_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ∃ C : ℝ, ∀ x ∈ Dminus f, h ≤ x 1 →
      ‖fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
            singleLayer f km hp (-1) ψ y)) x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
