-- Prove2me | Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
-- name    : BosonicResources.gaussian_overlap
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T08:26:16.983022+00:00
-- url     : https://prove2.me/theorems/e5de55d9-546a-4eea-8303-723b0bd4ff4a
-- title:
--   Overlap of two Gaussian states: $\operatorname{Tr}(\rho_1\rho_2)=\det(\Sigma_1+\Sigma_2)^{-1/2}e^{-\frac12\delta^T(\Sigma_1+\Sigma_2)^{-1}\delta}$, and $\Sigma\succ0$
-- statement:
--   Let $\rho_1=\rho(\mu_1,\Sigma_1)$ and $\rho_2=\rho(\mu_2,\Sigma_2)$ be two $n$-mode Gaussian states, pure or mixed, with means $\mu_1,\mu_2\in\mathbb R^{2n}$ and covariance matrices $\Sigma_1,\Sigma_2$ (convention: the vacuum has covariance $\tfrac12I$). Then
--
--   1. the covariance matrices $\Sigma_1$ and $\Sigma_2$ are positive definite;
--   2. the trace $\operatorname{Tr}(\rho_1\rho_2)=\sum_u\sum_v(\rho_1)_{uv}(\rho_2)_{vu}$, written in the Fock basis, converges as an iterated series;
--   3. with $\delta=\mu_1-\mu_2$,
--
--   $$
--   \operatorname{Tr}(\rho_1\rho_2)\;=\;\frac{1}{\sqrt{\det(\Sigma_1+\Sigma_2)}}\;\exp\!\Big(-\frac12\,\delta^{T}(\Sigma_1+\Sigma_2)^{-1}\delta\Big).
--   $$
--
--   When one of the two states is pure, $\operatorname{Tr}(\rho_1\rho_2)$ is their fidelity, and the identity is Lemma A.1 of the source. Without any purity assumption it still gives the overlap; for $\rho_1=\rho_2$ it is the purity $\operatorname{Tr}\rho^2=\big(2^n\sqrt{\det\Sigma}\big)^{-1}$, and with a Gaussian measurement seed in the role of $\rho_1$ it gives the outcome density of a Gaussian measurement.
--
--   **Formalization Note** Gaussian states are `BosonicLearn.IsGaussianState` (defined through the characteristic function), quadratures in the grouped order $(q_1,\dots,q_n,p_1,\dots,p_n)$. The source states the formula under the assumption that at least one state is pure, because it calls the left-hand side the fidelity; the trace identity itself needs no such assumption.
-- source:
--   Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, What resources are needed for optimal learning of bosonic Gaussian states?, https://arxiv.org/abs/2603.18136, App. A.1, Lemma A.1, Eq. (S10) (quoting Spedalieri, Weedbrook, Pirandola, A limit formula for the quantum fidelity, J. Phys. A 46(2):025304, 2012): F(ρ₁,ρ₂) := Tr(ρ₁ρ₂) = (det(Σ₁+Σ₂))^{-1/2} exp(−½ (µ₁−µ₂)ᵀ (Σ₁+Σ₂)⁻¹ (µ₁−µ₂)); Sec. 2 (covariance matrices of Gaussian states are positive definite)

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open scoped Matrix

namespace BosonicResources

/-- **Overlap of two Gaussian states: `Tr(ρ₁ρ₂) = det(Σ₁+Σ₂)^{-1/2} exp(−½ (µ₁−µ₂)ᵀ(Σ₁+Σ₂)⁻¹(µ₁−µ₂))`.**
Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, *What resources are needed for optimal learning of bosonic
Gaussian states?*, arXiv:2603.18136, Lemma A.1, Eq. (S10) (App. A.1), quoting [SWP12]: "For two n-mode Gaussian states
ρ₁ = ρ(µ₁,Σ₁) and ρ₂ = ρ(µ₂,Σ₂), when at least one of them is pure, their fidelity is given by
F(ρ₁,ρ₂) := Tr(ρ₁ρ₂) = (det(Σ₁+Σ₂))^{-1/2} exp(−½ (µ₁−µ₂)ᵀ (Σ₁+Σ₂)⁻¹ (µ₁−µ₂))."

For any two Gaussian states `ρ₁ = ρ(µ₁, Σ₁)` and `ρ₂ = ρ(µ₂, Σ₂)` on `n` modes (pure or mixed):
1. the covariance matrices `Σ₁`, `Σ₂` are positive definite;
2. the trace `Tr(ρ₁ρ₂) = ∑_u ∑_v (ρ₁)_{uv} (ρ₂)_{vu}` converges as an iterated series in the Fock basis;
3. `Tr(ρ₁ρ₂) = (det(Σ₁ + Σ₂))^{-1/2} exp(−½ (µ₁ − µ₂)ᵀ (Σ₁ + Σ₂)⁻¹ (µ₁ − µ₂))`.

**Formalization Note.** The identity for `Tr(ρ₁ρ₂)` does not need a purity assumption; purity is what makes
`Tr(ρ₁ρ₂)` equal to the fidelity, which is how Lemma A.1 is phrased (`lemma_A1` is the special case). With
`ρ₁ = ρ₂` it gives the purity `Tr ρ² = (2ⁿ √det Σ)⁻¹`. Covariances are in the paper's convention (vacuum `½I`),
grouped order `(q₁,…,qₙ,p₁,…,pₙ)`. -/
theorem gaussian_overlap {n : ℕ} (ρ₁ ρ₂ : State (Occupation (Fin n))) (μ₁ μ₂ : Fin n ⊕ Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (h₁ : IsGaussianState ρ₁ μ₁ S₁) (h₂ : IsGaussianState ρ₂ μ₂ S₂) :
    S₁.PosDef ∧ S₂.PosDef ∧
    (∀ u : Occupation (Fin n), Summable (fun v : Occupation (Fin n) =>
      ρ₁.coefficients u v * ρ₂.coefficients v u)) ∧
    Summable (fun u : Occupation (Fin n) => ∑' v : Occupation (Fin n),
      ρ₁.coefficients u v * ρ₂.coefficients v u) ∧
    ∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n), ρ₁.coefficients u v * ρ₂.coefficients v u =
      ((1 / Real.sqrt (S₁ + S₂).det *
        Real.exp (-(1 / 2) * ((μ₁ - μ₂) ⬝ᵥ ((S₁ + S₂)⁻¹ *ᵥ (μ₁ - μ₂)))) : ℝ) : ℂ) := by sorry

end BosonicResources
