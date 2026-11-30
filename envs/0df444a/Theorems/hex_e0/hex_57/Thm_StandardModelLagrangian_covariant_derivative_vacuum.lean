-- Prove2me | Theorems.hex_e0.hex_57.Thm_StandardModelLagrangian_covariant_derivative_vacuum
-- name    : StandardModelLagrangian.covariant_derivative_vacuum
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T13:01:11.441353+00:00
-- url     : https://prove2.me/theorems/e057d7b5-e691-52ad-be91-4c8cc3969abc
-- title:
--   Covariant derivative of the vacuum (eq. (13))
-- statement:
--   Eq. (13): the covariant derivative of the unitary-gauge vacuum $\langle\varphi\rangle_0 = (0, v/\sqrt{2})$ of eq. (5) has only charged-current and neutral-current components,
--
--   $$D_\mu\langle\varphi\rangle_0 = \frac{i g_2 v}{2}\begin{pmatrix} W^+_\mu \\[2pt] -\,Z_\mu/(\sqrt{2}\cos\theta_w)\end{pmatrix},$$
--
--   i.e. component $0$ equals $(i g_2 v/2)\,W^+_\mu$ and component $1$ equals $(i g_2 v/2)\,\big(-Z_\mu/(\sqrt{2}\cos\theta_w)\big)$. Hypotheses: $W_\mu$ traceless (from the preamble of eq. (6), used to replace $W_{22}$ by $-W_{11}$), $W_\mu$ Hermitian (so the real combination $Z_\mu$ is read off the matrix entries), and the coupling relation $g_1\cos\theta_w = g_2\sin\theta_w$ of eq. (10).
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (13), with the standing hypotheses of the eq. (6) preamble and eq. (10);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge
import Definitions.hex_4c.hex_be.Def_StandardModelLagrangian_Covariant

namespace StandardModelLagrangian

/-- Eq. (13): the covariant derivative of the unitary-gauge vacuum
`D_μ⟨φ⟩₀ = (i g₂ v / 2) (W⁺_μ, -Z_μ / (√2 cos θ_w))ᵀ`, for traceless
Hermitian `W_μ` (eq. (6) preamble) and the coupling relation
`e = g₂ sin θ_w = g₁ cos θ_w` of eq. (10). -/
theorem covariant_derivative_vacuum (d : SMFieldData) (p : SMParameters)
    (htrace : ∀ x : Spacetime, ∀ μ : Fin 4, (d.W x μ).trace = 0)
    (hherm : ∀ x : Spacetime, ∀ μ : Fin 4, Matrix.IsHermitian (d.W x μ))
    (hg : p.g1 * Real.cos p.thetaW = p.g2 * Real.sin p.thetaW)
    (x : Spacetime) (μ : Fin 4) :
    derivVac d p μ x 0 = (Complex.I * p.g2 * p.v / 2) * Wplus d p μ x
      ∧ derivVac d p μ x 1
        = (Complex.I * p.g2 * p.v / 2) * (-(Zmu d p μ x : ℂ) / (√2 * Real.cos p.thetaW)) := by
  sorry

end StandardModelLagrangian
