-- Prove2me | Theorems.hex_f6.hex_47.Thm_PlanckThermal_eq_B8
-- name    : PlanckThermal.eq_B8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:52.155068+00:00
-- url     : https://prove2.me/theorems/f6479d0c-463c-5218-9f2b-5e7b9cca7b8b
-- title:
--   Eqs. (B.7)–(B.8) — Bures-angle speed limit $D(\rho_S(\tau,H_1),\rho_S(\tau,H_2))\le\tau\|H_1-H_2\|/(2\hbar)$
-- statement:
--   For every thermalization machine, every $\tau\ge0$ and Hermitian $H_1,H_2$ on $S$:
--
--   1. (B.7) $\displaystyle D^2\big(\rho_{SM}(\tau,H_1),\rho_{SM}(\tau,H_2)\big)\le\frac{\tau^2\|H_1-H_2\|^2}{4\hbar^2}$;
--   2. (B.8) $\displaystyle D\big(\rho_S(\tau,H_1),\rho_S(\tau,H_2)\big)\le\frac{\tau\,\|H_1-H_2\|}{2\hbar}$.
--
--   Here $D=D_A$ is the Bures angle. This is the dynamical half of the Planckian bound: a machine cannot make the outputs for two system Hamiltonians more distinguishable than the Hamiltonians themselves allow in time $\tau$.
--
--   Differences from the source:
--   - encoding: system $S$ and machine $M$ "of no restricted size" → finite index types of any cardinality for $S$ and for the ancilla $M$; reason: all tools of the paper ((A.8)–(A.13), (B.4)) are stated for density matrices; every finite dimension is allowed
--   - reading: machine Hamiltonians $V_{SM}(t)$, $H_M(t)$ with no stated regularity → a continuous Hermitian control $K(t)=V_{SM}(t)+\mathbb 1\otimes H_M(t)$ on $S\otimes M$; reason: the Schrödinger equation (3) must have a solution; continuity guarantees a unique propagator. Excluded: discontinuous or merely measurable controls and instantaneous kicks
--   - encoding: $U(t)=\mathcal T\exp\big(\tfrac{i}{\hbar}\int_0^t H_{\rm tot}\big)$ (B.2) → $U$ solves $i\hbar\,\partial_tU=H_{\rm tot}(t)U$, $U(0)=\mathbb 1$; reason: the sign in (B.2) is a slip; (3) and (C.2) fix $\dot\rho=-\tfrac{i}{\hbar}[H,\rho]$
--   - encoding: $\lambda_{\max}(A)-\lambda_{\min}(A)$ (A.14) → supremum minus infimum of the Rayleigh quotient $\mathrm{Re}\langle v,Av\rangle$ over unit vectors; reason: for Hermitian $A$ these are its largest and smallest eigenvalues
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (B.7)–(B.8), p. SM 3 (PDF p. 10)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eqs. (B.7)–(B.8)** (p. SM 3). For every thermalization machine, `τ ≥ 0` and Hermitian
`H₁, H₂` on `S`:
(B.7) `D_A(ρ_SM(τ, H₁), ρ_SM(τ, H₂)) ≤ τ‖H₁ − H₂‖/(2ℏ)` (equivalently `D² ≤ τ²‖H₁ − H₂‖²/(4ℏ²)`), and
(B.8) `D_A(ρ_S(τ, H₁), ρ_S(τ, H₂)) ≤ τ‖H₁ − H₂‖/(2ℏ)`. -/
theorem eq_B8 {d : Type} [Fintype d] [DecidableEq d] (ℏ : ℝ) (hℏ : 0 < ℏ) (Mc : Machine d)
    (H₁ H₂ : Matrix d d ℂ) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (τ : ℝ) (hτ : 0 ≤ τ) :
    buresAngle (Mc.outSM ℏ H₁ τ) (Mc.outSM ℏ H₂ τ) ^ 2 ≤
        τ ^ 2 * specSeminorm (H₁ - H₂) ^ 2 / (4 * ℏ ^ 2) ∧
    buresAngle (Mc.outS ℏ H₁ τ) (Mc.outS ℏ H₂ τ) ≤ τ * specSeminorm (H₁ - H₂) / (2 * ℏ) := by sorry

end PlanckThermal
