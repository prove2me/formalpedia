-- Prove2me | Theorems.hex_ea.hex_17.Thm_RoughSurfaceScattering_mop_potentials_vanish
-- name    : RoughSurfaceScattering.mop_potentials_vanish
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T07:43:20.774802+00:00
-- url     : https://prove2.me/theorems/ea1751c8-14ba-5201-8474-772a130591e8
-- title:
--   Vanishing layer potentials force zero densities
-- statement:
--   Under (2.2), let $h_-<f^-\le f^+<h_+$, $0<\alpha<1$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$. If $\mathcal D^+_{k_+,h_-}\varphi+\mathcal S^+_{k_+,h_-}\psi=0$ in $D^+$ and $\mathcal D^-_{k_-,h_+}\varphi+\mathcal S^-_{k_-,h_+}\psi=0$ in $D^-$, then $\varphi=\psi=0$.
--   *Proof (paper).* By the jump relations (4.6)-(4.8), $v_-=-\mu u_-$ in $D^+_{h_+}$ and $v_+=u_+$ in $D^-_{h_-}$ solve the impedance-transmission problem (4.9) in the two strips. Green's formula gives (4.10)-(4.12), so the traces decay (4.11), (4.13), and $v_\pm\to0$ at infinity. Hence $v_\pm=\partial_2v_\pm=0$ on $\Gamma_{h_\pm}$, and Holmgren's theorem gives $v_\pm=0$. The jump relations then give $\varphi=\psi=0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, proof of Theorem 4.2 (second step: equations (4.6)-(4.13), Holmgren's theorem and the jump relations).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Second half of the proof of Theorem 4.2: if the layer potentials (4.1)-(4.2) of
`φ ∈ BC^{1,α}(Γ)`, `ψ ∈ BC^{0,α}(Γ)` vanish in `D^+` and `D^-` respectively, then
`φ = ψ = 0` (impedance problems in the complementary strips and jump relations). -/
theorem mop_potentials_vanish (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hzp : ∀ x ∈ Dplus f, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x = 0)
    (hzm : ∀ x ∈ Dminus f, doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x = 0) :
    (∀ s, φ s = 0) ∧ ∀ s, ψ s = 0 := by
  sorry

end RoughSurfaceScattering
