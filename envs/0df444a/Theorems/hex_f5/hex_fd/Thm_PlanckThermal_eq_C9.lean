-- Prove2me | Theorems.hex_f5.hex_fd.Thm_PlanckThermal_eq_C9
-- name    : PlanckThermal.eq_C9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:42.828484+00:00
-- url     : https://prove2.me/theorems/f5fd1613-50c3-5611-9b8e-63817e3ea959
-- title:
--   Eq. (C.9) — triangle step $D(\tilde\rho_1,\tilde\rho_2)\ge D(\omega_1,\omega_2)-2\varepsilon$
-- statement:
--   Let $\rho_1,\rho_2,\omega_1,\omega_2$ be density matrices of the same finite dimension and $\varepsilon\in\mathbb R$. If $D_A(\rho_i,\omega_i)\le\varepsilon$ for $i=1,2$, then
--
--   $$
--   D_A(\rho_1,\rho_2)\ge D_A(\omega_1,\omega_2)-2\varepsilon.
--   $$
--
--   Applied with $\rho_i=\tilde\rho_S(\tau,H_i)$ and $\omega_i=\omega(\beta,H_i)$ for two Hamiltonians of a thermalizing set (C.8), it is the starting point of the Planckian bound: thermalization forces the outputs apart.
--
--   Differences from the source:
--   - generalization: the outputs $\tilde\rho_S(\tau,H_i)$ and Gibbs states $\omega(\beta,H_i)$ → arbitrary density matrices $\rho_i,\omega_i$; reason: the step uses only the triangle inequality; the paper's instance is the special case
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (C.9), p. SM 6 (PDF p. 13)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (C.9)** (p. SM 6). If two states are each within Bures angle `ε` of their targets,
`D_A(ρᵢ, ωᵢ) ≤ ε` (`i = 1, 2`), then `D_A(ρ₁, ρ₂) ≥ D_A(ω₁, ω₂) − 2ε`. Applied with
`ρᵢ = ρ̃_S(τ, Hᵢ)` and `ωᵢ = ω(β, Hᵢ)` for `H₁, H₂` in a thermalizing set (C.8). -/
theorem eq_C9 {d : Type} [Fintype d] [DecidableEq d] (ρ₁ ρ₂ ω₁ ω₂ : Matrix d d ℂ)
    (hρ₁ : IsDensity ρ₁) (hρ₂ : IsDensity ρ₂) (hω₁ : IsDensity ω₁) (hω₂ : IsDensity ω₂) (ε : ℝ)
    (h₁ : buresAngle ρ₁ ω₁ ≤ ε) (h₂ : buresAngle ρ₂ ω₂ ≤ ε) :
    buresAngle ω₁ ω₂ - 2 * ε ≤ buresAngle ρ₁ ρ₂ := by sorry

end PlanckThermal
