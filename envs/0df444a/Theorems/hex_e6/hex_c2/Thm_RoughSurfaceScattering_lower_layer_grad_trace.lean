-- Prove2me | Theorems.hex_e6.hex_c2.Thm_RoughSurfaceScattering_lower_layer_grad_trace
-- name    : RoughSurfaceScattering.lower_layer_grad_trace
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:03:10.917778+00:00
-- url     : https://prove2.me/theorems/e6c2a11c-9166-5471-9e9b-4b7d92aaf17f
-- title:
--   Continuous boundary trace of the gradient of the lower layer potentials from below
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. Use the kernel $G^{-(I)}_{k_-}(\cdot,\cdot;h_+)$. There is a continuous $g$ such that for every $s$, $\nabla(\mu^{-1}(\mathcal D\varphi+\mathcal S\psi))(x)\to g(s)$ as $x\to(s,f(s))$ with $x\in D^-$.
--   *Proof sketch.* Same as the upper case, from the $D^-$ side (Colton–Kress Thms 3.2–3.3).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.2-3.3 (gradients of layer potentials extend continuously to the boundary); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_layer_grad_trace (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
            singleLayer f km hp (-1) ψ y)) x)
        (𝓝[Dminus f] (gpt f s)) (𝓝 (g s)) := by
  sorry

end RoughSurfaceScattering
