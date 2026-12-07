-- Prove2me | Theorems.hex_f5.hex_f0.Thm_RoughSurfaceScattering_lower_layer_interior_bound
-- name    : RoughSurfaceScattering.lower_layer_interior_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:55:34.291746+00:00
-- url     : https://prove2.me/theorems/f5f0981f-c68c-51b4-aef0-6f2bd0295108
-- title:
--   Boundedness of the lower layer potentials in the strip below Gamma
-- statement:
--   Under the hypotheses of the lower jump relation, let $h<\inf f$. Then $\mathcal D\varphi+\mathcal S\psi$ (kernel $G^{-(I)}_{k_-}(\cdot,\cdot;h_+)$) is bounded on $\{x\in D^-: x_2\ge h\}$.
--   *Proof sketch.* As in the upper case: far part by kernel decay, near part by the log singularity and the uniform $C^{0,\alpha}$ double-layer estimate on $C^{1,1}$ arcs.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations of the layer potentials, used for the ansatz (4.5)); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (jump relations: single layer continuous, double layer jumps by +-phi/2, direct values continuous on Gamma); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3 (layer potentials with impedance half-plane Green's function on rough surfaces).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_layer_interior_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km : ℝ) (hkm : 0 < km)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ∃ C : ℝ, ∀ x ∈ Dminus f, h ≤ x 1 →
      ‖doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
