-- Prove2me | Theorems.hex_f0.hex_d6.Thm_QuantumOnePCA369_PauliPCA_lemma41_top_eigvec_infidelity
-- name    : QuantumOnePCA369.PauliPCA.lemma41_top_eigvec_infidelity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:19.709275+00:00
-- url     : https://prove2.me/theorems/f0d692fd-605b-589b-97e5-95f92c5dddb1
-- title:
--   Lemma 4.1: $1-|\langle\phi|\psi\rangle|^2\le\frac{\lambda}{\Delta}\|(I-\Pi)\psi\|^2$
-- statement:
--   Let $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ with $|\psi\rangle$ a unit vector, $\lambda\ge0$, $\nu\succeq0$, $\langle\psi|\nu|\psi\rangle=0$, and spectral tolerance $\lambda-\|\nu\|_\infty\ge\Delta>0$. Let $\Pi$ be an orthogonal projection, and let $|\phi\rangle$ be a unit top eigenvector of $\Pi\sigma\Pi$ lying in the range of $\Pi$:
--
--   $$\Pi\sigma\Pi\,|\phi\rangle=\lambda_1(\Pi\sigma\Pi)\,|\phi\rangle,\qquad \Pi|\phi\rangle=|\phi\rangle .$$
--
--   Then
--
--   $$\Delta\,\big(1-|\langle\psi|\phi\rangle|^2\big)\ \le\ \lambda\,\|(I-\Pi)|\psi\rangle\|_2^2,\qquad\text{i.e.}\qquad 1-|\langle\phi|\psi\rangle|^2\le\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2 .$$
--
--   This is the first conclusion in the proof of Lemma 4.1. The top eigenvector of the compressed spike is close to the true signal $|\psi\rangle$ whenever $\Pi$ captures most of $|\psi\rangle$. Davis–Kahan is then applied to the noisy matrix $\Pi\sigma\Pi+\xi$ relative to $|\phi\rangle$.
--
--   **Formalization Note** $\lambda_1(\Pi\sigma\Pi)$ is `hH.eigenvalues₀ ⟨0, h0⟩` (decreasing order). The condition $\Pi|\phi\rangle=|\phi\rangle$ holds automatically for a top eigenvector when $\Pi\sigma\Pi\neq0$, the case the paper treats. The proof combines the platform theorems `lemma41_top_eigenvalue_ge`, `projected_top_infidelity_bound` and `hermitian_rayleigh_bounds`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (pp. 12–13): "Let $|\phi\rangle$ be a top eigenvector of $\Pi\sigma\Pi$. By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$. Also, since the support of $\nu$ is orthogonal to $|\psi\rangle$, $\lambda_1(\Pi\sigma\Pi)\le\langle\phi|\sigma|\phi\rangle\le\lambda|\langle\psi|\phi\rangle|^2+\|\nu\|_\infty(1-|\langle\phi|\psi\rangle|^2)$. Using both inequalities, we have $1-|\langle\phi|\psi\rangle|^2\le\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2$."

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma41_top_eigvec_infidelity :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ϕ : ι → ℂ) (lam Δ : ℝ) (ν P : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → star ϕ ⬝ᵥ ϕ = 1 → 0 ≤ lam → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → 0 < Δ → Δ ≤ lam - ‖ν‖ → Pᴴ = P → P * P = P → ∀ (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian) (h0 : 0 < Fintype.card ι), P *ᵥ ϕ = ϕ → (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ ϕ = (hH.eigenvalues₀ ⟨0, h0⟩ : ℂ) • ϕ → Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤ lam * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by sorry

end QuantumOnePCA369.PauliPCA
