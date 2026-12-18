-- Prove2me | Theorems.hex_fd.hex_68.Thm_PlanckThermal_eq_C10
-- name    : PlanckThermal.eq_C10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:11.515434+00:00
-- url     : https://prove2.me/theorems/fd68c811-2659-5c56-89a0-69c72e052c97
-- title:
--   Eq. (C.10) — time averaging cannot increase $D^2$ beyond its maximum over $[0,\tau]$
-- statement:
--   Let $\mu$ be a probability measure concentrated on $[0,\tau]$ and $t\mapsto\rho_1(t),\rho_2(t)$ paths of density matrices, continuous on $[0,\tau]$, with averages $\tilde\rho_i=\int\rho_i(t)\,d\mu(t)$. Then
--
--   $$
--   D_A^2(\tilde\rho_1,\tilde\rho_2)\le\max_{0\le t\le\tau}D_A^2\big(\rho_1(t),\rho_2(t)\big),
--   $$
--
--   that is, some $t\in[0,\tau]$ has $D_A^2(\tilde\rho_1,\tilde\rho_2)\le D_A^2(\rho_1(t),\rho_2(t))$.
--
--   Together with (B.8) this lets the Planckian bound tolerate a finite time resolution of the measuring device.
--
--   Differences from the source:
--   - generalization: a weight function, $\tilde\rho_S=\int_0^\tau dt\,\mu(t)\rho_S(t)$, $\int_0^\tau\mu=1$ → any probability measure $\mu$ concentrated on $[0,\tau]$; reason: includes every weight function and the point mass at $\tau$
--   - generalization: the machine outputs $\rho_S(t,H_i)$ → arbitrary paths of density matrices continuous on $[0,\tau]$; reason: machine outputs are such paths
--   - encoding: $\le\max_{0\le t\le\tau}$ → $\le$ the value at some $t\in[0,\tau]$; reason: the maximum of a continuous function on $[0,	au]$ is attained
--   - encoding: fidelity $F(\rho,\sigma)=(\mathrm{Tr}\sqrt{\sqrt\sigma\rho\sqrt\sigma})^2$ (A.1) → the published `WildeQIT.fidelity` $\|\sqrt\rho\sqrt\sigma\|_1^2$; reason: the two expressions agree on positive semidefinite matrices, the only arguments used
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (C.10), p. SM 6 (PDF p. 13)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix MeasureTheory

namespace PlanckThermal

/-- **Eq. (C.10)** (p. SM 6). Let `μ` be a probability measure concentrated on `[0, τ]` and
`ρ₁, ρ₂` paths of density matrices, continuous on `[0, τ]`. The time averages
`ρ̃ᵢ = ∫ ρᵢ(t) dμ(t)` satisfy `D_A²(ρ̃₁, ρ̃₂) ≤ max_{0 ≤ t ≤ τ} D_A²(ρ₁(t), ρ₂(t))`: some
`t ∈ [0, τ]` has `D_A²(ρ̃₁, ρ̃₂) ≤ D_A²(ρ₁(t), ρ₂(t))`. -/
theorem eq_C10 {d : Type} [Fintype d] [DecidableEq d] (τ : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 τ)ᶜ = 0) (ρ₁ ρ₂ : ℝ → Matrix d d ℂ)
    (hc₁ : ContinuousOn ρ₁ (Set.Icc 0 τ)) (hc₂ : ContinuousOn ρ₂ (Set.Icc 0 τ))
    (hd₁ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₁ t)) (hd₂ : ∀ t ∈ Set.Icc 0 τ, IsDensity (ρ₂ t)) :
    ∃ t ∈ Set.Icc 0 τ,
      buresAngle (matIntegral μ ρ₁) (matIntegral μ ρ₂) ^ 2 ≤ buresAngle (ρ₁ t) (ρ₂ t) ^ 2 := by sorry

end PlanckThermal
