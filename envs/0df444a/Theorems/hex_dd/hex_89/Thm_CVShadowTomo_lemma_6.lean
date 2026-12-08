-- Prove2me | Theorems.hex_dd.hex_89.Thm_CVShadowTomo_lemma_6
-- name    : CVShadowTomo.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:24.680874+00:00
-- url     : https://prove2.me/theorems/dd89a7db-1064-5989-b90e-6aaff9e18f0e
-- title:
--   Lemma 6 — the reduced shadow $\hat\rho_A(Z_A)$ is integrable and $\mathbb E[\hat\rho_A(Z_A)]=\operatorname{Tr}[\rho_AZ_A]$
-- statement:
--   Let $\mu$ be a probability measure on $\mathrm{Sp}(2m)$, $T\in\mathrm{Sp}(2m)$ and $\rho$ an $m$-mode state. Then $p_T(S,x)=\langle Tx|U_{TS}\rho U_{TS}^\dagger|Tx\rangle$ is a probability density with respect to $\mu\otimes\frac{d^{2m}x}{(2\pi)^m}$ on $\mathrm{Sp}(2m)\times\mathbb R^{2m}$, and for every region $A$ of $|A|=r$ modes:
--   1. for every $Z_A\in\mathfrak S(\mathcal H_r)_0$ the random variable $\hat\rho_A(Z_A)$ of (69) is integrable and $\mathbb E[\hat\rho_A(Z_A)]=\operatorname{Tr}[\rho_AZ_A]$;
--   2. the same holds for every $Z_A\in\mathfrak S(\mathcal H_r)$ such that the function (70), $(S,x,u)\mapsto\chi_{Z_A}(u)\chi_{|Tx\rangle\langle Tx|}(TS(u,0)^\intercal)p_T(S,x)/f_{\mu,T}(u,0)$, is integrable with respect to $\mu\otimes\frac{d^{2m}x}{(2\pi)^m}\otimes\frac{d^{2r}u}{(2\pi)^r}$.
--
--   Differences from the source:
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - encoding: operators given by their characteristic function: U_S Z U_S^† (35), 𝒢_{X,Y}(Z) (46), U_T^†|0⟩⟨0|U_T → `ofChar χ`, the Weyl inversion (29) ⟨n|Z|n′⟩ = ∫ d^{2m}x/(2π)^m χ(x)⟨n|D(−x)|n′⟩; U_S Z U_S^† = ofChar(x ↦ χ_Z(S^{−1}x)); reason: (29) inverts (28) on trace-class operators, and U_S^† D(x) U_S = D(S^{−1}x) by (35); only conjugation by U_S enters, so the metaplectic phase of U_S is irrelevant
--   - reading: μ a probability distribution on Sp(2m) (p. 8) → `IsSympProb μ`: a probability measure on real 2m × 2m matrices carried by the symplectic matrices (μ-a.e. S S Ω S^⊺ = Ω); reason: Sp(2m) is a closed subset of the matrices; a probability measure on it is the same as one on matrices concentrated on it
--   - reading: “the conditional expectation is taken with respect to the probability density function p_T(S, x)” → an additional conclusion that p_T·(μ ⊗ d^{2m}x/(2π)^m) is a probability measure, and the expectation is the integral against it; reason: the lemma presupposes that p_T is a probability density; stating it keeps the expectation meaningful
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Lemma 6, p. 10

import Mathlib
import Definitions.hex_2d.hex_91.Def_CVShadowTomo_Protocol

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

/-- Lemma 6 (arXiv:2211.07578v2, p. 10). Let `μ` be a probability measure on `Sp(2m)`,
`T ∈ Sp(2m)` and `ρ` an `m`-mode state. The function `p_T(S, x) = ⟨Tx|U_{TS} ρ U_{TS}^†|Tx⟩` is a
probability density with respect to `μ ⊗ d^{2m}x/(2π)^m` on `Sp(2m) × ℝ^{2m}`. For every region
`A` of `r = |A|` modes and every `Z_A ∈ 𝔖(ℋ_r)₀`, the reduced shadow `ρ̂_A(Z_A)` of (69) is
integrable and `𝔼[ρ̂_A(Z_A)] = Tr[ρ_A Z_A]`. The same holds for every `Z_A ∈ 𝔖(ℋ_r)` for which
the function (70) is integrable with respect to `μ ⊗ d^{2m}x/(2π)^m ⊗ d^{2r}u/(2π)^r`. -/
theorem lemma_6 {m : ℕ} (μ : Measure (PMat (Fin m))) (hμ : IsSympProb μ) (T : PMat (Fin m))
    (hT : IsSymplectic T) (ρ : State (Occ (Fin m))) (A : Finset (Fin m)) :
    IsProbabilityMeasure (roundMeasure μ T ρ.coefficients) ∧
      (∀ Z : Op A, IsSchwartzOp0 Z →
        Integrable (fun p => reducedShadow μ T A Z p.1 p.2) (roundMeasure μ T ρ.coefficients) ∧
          ∫ p, reducedShadow μ T A Z p.1 p.2 ∂(roundMeasure μ T ρ.coefficients) =
            opTrace (opMul (reduce A ρ.coefficients) Z)) ∧
      (∀ Z : Op A, IsSchwartzOp Z →
        Integrable (fn70 μ T ρ.coefficients A Z)
          (μ.prod (((ENNReal.ofReal ((2 * Real.pi) ^ m))⁻¹ • (volume : Measure (Phase (Fin m)))).prod
            ((ENNReal.ofReal ((2 * Real.pi) ^ A.card))⁻¹ • (volume : Measure (Phase A))))) →
        Integrable (fun p => reducedShadow μ T A Z p.1 p.2) (roundMeasure μ T ρ.coefficients) ∧
          ∫ p, reducedShadow μ T A Z p.1 p.2 ∂(roundMeasure μ T ρ.coefficients) =
            opTrace (opMul (reduce A ρ.coefficients) Z)) := by sorry

end CVShadowTomo
