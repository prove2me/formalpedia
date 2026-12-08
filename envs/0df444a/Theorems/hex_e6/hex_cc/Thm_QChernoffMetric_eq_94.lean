-- Prove2me | Theorems.hex_e6.hex_cc.Thm_QChernoffMetric_eq_94
-- name    : QChernoffMetric.eq_94
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:57.606493+00:00
-- url     : https://prove2.me/theorems/e6cc755c-7c58-53eb-ac9a-fdd3ac4e93da
-- title:
--   Eq. (94) — Gaussian states differing by a displacement: $s^*=1/2$, $Q=\exp[-\frac{|\delta|^2}2(e^{-2r}\cos^2\theta+e^{2r}\sin^2\theta)\tanh\frac\beta4]$ (corrected: sign of φ in $\mathcal S(r,\phi)$)
-- statement:
--   If $\rho_1=\mathcal D(\delta)\rho_0\mathcal D(\delta)^\dagger$ with $\rho_0=\rho(\beta,\xi,r,\phi)$, $\beta>0$, $A=S_{r,\phi}S_{r,\phi}^t$: $Q_s=e^{-(\gamma_{s\beta}+\gamma_{(1-s)\beta})^{-1}\delta^tA^{-1}\delta}$ (92), using $2N_{\beta,s}N_{\beta,1-s}=\gamma_{s\beta}+\gamma_{(1-s)\beta}$ (93); $Q_s$ attains its minimum at $s^*=1/2$, and
--   $$Q=\exp\Big(-\frac1{2\gamma_{\beta/2}}\delta^tA^{-1}\delta\Big)=\exp\Big(-\frac12\delta^tO_\phi D_{2r}^{-1}O_\phi^t\delta\tanh\frac\beta4\Big)=\exp\Big[-\frac{|\delta|^2}2(e^{-2r}\cos^2\theta+e^{2r}\sin^2\theta)\tanh\frac\beta4\Big],$$
--   $\theta=\varphi-\phi$ for $\delta=O_\varphi(|\delta|,0)^t$.
--
--   Differences from the source:
--   - correction: squeezing operator S(r, φ) = exp[(r/2)(e^{−i2φ}a² − e^{i2φ}(a†)²)] (p. 14), stated to induce S_{r,φ} = O_φ D_r O_φᵗ (Eq. (87)) → S(r, φ) is the unitary with S†aS = a cosh r − e^{−2iφ} a† sinh r, i.e. exp[(r/2)(e^{2iφ}a² − e^{−2iφ}(a†)²)], so that ρ(β, ξ, r, φ) has covariance matrix γ_β O_φ D_{2r} O_φᵗ; reason: evidence: with the printed operator, S†q̂S ≈ q̂ − r(q̂ cos 2φ + p̂ sin 2φ), so S†ρ_βS has covariance γ_β(𝟙 + 2r[[cos 2φ, sin 2φ], [sin 2φ, −cos 2φ]]) + O(r²) = γ_β O_{−φ}D_{2r}O_{−φ}ᵗ, while (87) and every formula of Sec. VII ((91)-(102)) use γ_β O_φ D_{2r} O_φᵗ; flipping the sign of φ in the operator restores (87); excluded cases: none
--   - encoding: D(u) = exp[i(u₂q̂ − u₁p̂)], S(r, φ) exponentials of unbounded operators on the Fock space; ρ^s, tr for trace-class operators → Fock space ℓ²(ℕ); D, S unitaries characterized by their Heisenberg relations a D = D(a + (u₁ + iu₂)/√2), a S = S(a cosh r − e^{−2iφ}a† sinh r) in Fock matrix elements (unique up to a phase, which cancels in ρ); ρ^s by the continuous functional calculus; tr A = Σ_n ⟨n|A|n⟩; reason: these relations are the defining Heisenberg actions of the paper's unitaries; existence is asserted in clause (o) of eq_91; same states
--   - encoding: displacement vector ξ of ρ(β, ξ, r, φ) (Eqs. (84), (86)) → ρ(β, ξ, r, φ) := D(ξ)† S† ρ_β S D(ξ) literally (Eq. (86)), whose mean quadrature vector is −ξ under the convention of (84); reason: every formula depends on the displacements only through δ ↦ δᵗMδ (quadratic), so the sign is immaterial
--   - reading: (92) first expression e^{−δᵗ(Γ̃₁+Γ̃₂)^{−1}δ} → the second expression e^{−(γ_{sβ}+γ_{(1−s)β})^{−1}δᵗA^{−1}δ}; reason: Γ̃₁ + Γ̃₂ is a misprint for Γ̃₀ + Γ̃₁ (notation); both expressions are equal
--   - encoding: Q = min_s Q_s; s* = 1/2 → IsMinOn on (0,1) at 1/2 and QchernOp (infimum over [0,1]) equal to the stated values; reason: footnote 3
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (94), p. 14

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

namespace QChernoffMetric

/-- **Eq. (94)** — Gaussian states with equal covariance matrices (arXiv:0708.2343v2, p. 14).
Let `β > 0`, `ρ₀ = ρ(β, ξ, r, φ)` and `ρ₁ = D(δ)ρ₀D(δ)†` (relative displacement `δ`), `A = S_{r,φ}S_{r,φ}ᵗ`.
(i) Eq. (92): `Q_s = exp[−δᵗA⁻¹δ/(γ_{sβ} + γ_{(1−s)β})]` for `s ∈ (0,1)`;
(ii) Eq. (93): `2 N_{β,s} N_{β,1−s} = γ_{sβ} + γ_{(1−s)β}`;
(iii) Eq. (94): `Q_s` attains its minimum over `(0,1)` at `s* = 1/2`, and
`Q = exp(−δᵗA⁻¹δ/(2γ_{β/2})) = exp(−½ δᵗA⁻¹δ tanh(β/4))
  = exp[−(|δ|²/2)(e^{−2r}cos²θ + e^{2r}sin²θ) tanh(β/4)]`, where `θ = ϕ − φ` is the angle between the
squeezing axis and `δ = O_ϕ(|δ|, 0)ᵗ`. -/
theorem eq_94 (β : ℝ) (hβ : 0 < β) (ξ δ : Fin 2 → ℝ) (r φ : ℝ) :
    let ρ₀ := gaussState β ξ r φ
    let ρ₁ := dispOp δ * ρ₀ * star (dispOp δ)
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
      QsOp ρ₀ ρ₁ s = Real.exp (-(quadInv (Amat r φ) δ / (gammaB (s * β) + gammaB ((1 - s) * β))))) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) 1,
      2 * Nfac β s * Nfac β (1 - s) = gammaB (s * β) + gammaB ((1 - s) * β)) ∧
    IsMinOn (QsOp ρ₀ ρ₁) (Set.Ioo 0 1) (1 / 2) ∧
    QchernOp ρ₀ ρ₁ = Real.exp (-(quadInv (Amat r φ) δ / (2 * gammaB (β / 2)))) ∧
    QchernOp ρ₀ ρ₁ = Real.exp (-((1 / 2 : ℝ) * quadInv (Amat r φ) δ * Real.tanh (β / 4))) ∧
    (∀ ϕ : ℝ, δ = ![Real.sqrt (δ 0 ^ 2 + δ 1 ^ 2) * Real.cos ϕ,
        -(Real.sqrt (δ 0 ^ 2 + δ 1 ^ 2) * Real.sin ϕ)] →
      QchernOp ρ₀ ρ₁ = Real.exp (-((δ 0 ^ 2 + δ 1 ^ 2) / 2 *
        (Real.exp (-2 * r) * Real.cos (ϕ - φ) ^ 2 + Real.exp (2 * r) * Real.sin (ϕ - φ) ^ 2) *
          Real.tanh (β / 4)))) := by sorry

end QChernoffMetric
