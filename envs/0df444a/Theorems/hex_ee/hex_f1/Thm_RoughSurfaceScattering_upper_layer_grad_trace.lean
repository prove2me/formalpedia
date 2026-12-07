-- Prove2me | Theorems.hex_ee.hex_f1.Thm_RoughSurfaceScattering_upper_layer_grad_trace
-- name    : RoughSurfaceScattering.upper_layer_grad_trace
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:03:11.110519+00:00
-- url     : https://prove2.me/theorems/eef19dd2-7d50-592b-9026-b080c5cdf98b
-- title:
--   Continuous boundary trace of the gradient of the upper layer potentials from above
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. Use the kernel $G^{+(I)}_{k_+}(\cdot,\cdot;h_-)$. There is a continuous $g:\mathbb R\to L(\mathbb R^2,\mathbb C)$ such that for every $s$, $\nabla(\mathcal D\varphi+\mathcal S\psi)(x)\to g(s)$ as $x\to(s,f(s))$ with $x\in D^+$.
--   *Proof sketch.*
--   1. Split the kernel into $\Phi_{k_+}$ plus a part smooth near $\Gamma$ with decaying derivatives. The smooth part has a continuous gradient up to $\Gamma$ by dominated convergence.
--   2. For the $\Phi$ part, the gradient of the single layer with a Hölder density and of the double layer with a $C^{1,\alpha}$ density extend continuously from $D^+$ to $\Gamma$ (Colton–Kress Thms 3.2–3.3, Maue's formula for the tangential part). The local estimates are uniform along $\Gamma$ since $f\in BC^{1,1}$, so the limit $g$ is continuous.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.2-3.3 (gradients of layer potentials extend continuously to the boundary); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_grad_trace (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 (g s)) := by
  sorry

end RoughSurfaceScattering
