-- Prove2me | Theorems.hex_f2.hex_43.Thm_RoughSurfaceScattering_upper_layer_boundary_trace
-- name    : RoughSurfaceScattering.upper_layer_boundary_trace
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:55:35.283908+00:00
-- url     : https://prove2.me/theorems/f24312aa-73bb-5bad-b7a0-8c2bf5bcb65e
-- title:
--   Jump relation from above for the upper layer potentials and continuity of their direct value on Gamma
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. Use the layer potentials $\mathcal D\varphi,\mathcal S\psi$ with kernel $G^{+(I)}_{k_+}(\cdot,\cdot;h_-)$ and normal $n'$ pointing into $D^+$. Then for every $s$:
--   $(\mathcal D\varphi+\mathcal S\psi)(x)\to(\mathcal D\varphi+\mathcal S\psi)(s,f(s))+\varphi(s)/2$ as $x\to(s,f(s))$ with $x\in D^+$.
--   Also, $t\mapsto(\mathcal D\varphi+\mathcal S\psi)(t,f(t))$ (the direct values on $\Gamma$) is continuous.
--   *Proof sketch.*
--   1. Split $G=\Phi_{k_+}+$ (a remainder smooth near $\Gamma$).
--   2. The remainder contributes continuous functions, using kernel decay $(1+|x_1-t|)^{-3/2}$ and dominated convergence.
--   3. For the $\Phi$ part, localise: the far part is again continuous by dominated convergence. The near part is the classical jump relation on a $C^{1,1}$ arc with Hölder densities (Colton–Kress Thm 3.1): the single layer is continuous across $\Gamma$, and the double layer has limit $K\varphi+\varphi/2$ from the side the normal points into. Continuity of the direct values follows from the same local estimates.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations of the layer potentials, used for the ansatz (4.5)); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (jump relations: single layer continuous, double layer jumps by +-phi/2, direct values continuous on Gamma); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3 (layer potentials with impedance half-plane Green's function on rough surfaces).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_boundary_trace (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    (∀ s : ℝ, Tendsto (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x)
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (doubleLayer f kp hm 1 φ (gpt f s) + singleLayer f kp hm 1 ψ (gpt f s) + φ s / 2))) ∧
      Continuous (fun t => doubleLayer f kp hm 1 φ (gpt f t) + singleLayer f kp hm 1 ψ (gpt f t)) := by
  sorry

end RoughSurfaceScattering
