-- Prove2me | Theorems.hex_e3.hex_7c.Thm_RoughSurfaceScattering_upper_potential_c2_below
-- name    : RoughSurfaceScattering.upper_potential_c2_below
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T17:05:26.012048+00:00
-- url     : https://prove2.me/theorems/e37c1d7c-8e1c-561d-9a8a-38cb3a2e2754
-- title:
--   C^2 regularity of the upper layer potential below the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $u_+=\mathcal D^+\varphi+\mathcal S^+\psi$ with kernel $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Then $u_+$ is $C^2$ on $D^-\cap U_{h_-}^+=\{h_-<x_2<f(x_1)\}$.
--   *Proof.* For $x$ at positive distance from $\Gamma$, the kernels are smooth in $x$. By (2.6), their derivatives up to order two are dominated, locally uniformly in $x$, by an integrable function of $y$. Differentiate under the integral sign ([42, Lemma 4.1]).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with the impedance Green's function G^{+(I)}(., .; h_-) of the half plane U_{h_-}^+), properties from [42, Lemma 4.1] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.1]): the upper layer potential is `C²` in `D^- ∩ U_{h₋}^+`. -/
theorem upper_potential_c2_below (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) (Dminus f ∩ {x | hm < x 1}) := by
  sorry

end RoughSurfaceScattering
