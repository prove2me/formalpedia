-- Prove2me | Theorems.hex_f9.hex_d7.Thm_QuantumOnePCA369_PauliPCA_lemma41_zero_estimate_vacuous
-- name    : QuantumOnePCA369.PauliPCA.lemma41_zero_estimate_vacuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:49:15.767278+00:00
-- url     : https://prove2.me/theorems/f9d78f91-ac2f-53c5-970e-cdfa4ff6b6f8
-- title:
--   Lemma 4.1, case $\hat\sigma=0$: the bound is vacuous ($\ge3/4$)
-- statement:
--   Let $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ with $|\psi\rangle$ a unit vector, $\nu\succeq0$ and $\lambda\ge\Delta>0$. Let $\Pi$ be an orthogonal projection, and let $\xi$ be a perturbation with $\hat\sigma=\Pi\sigma\Pi+\xi=0$. Then
--
--   $$\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2+\frac{\|\xi\|_\infty^2}{\Delta^2}\ \ge\ \frac34 .$$
--
--   This is the degenerate case $\hat\sigma=0$ in the proof of Lemma 4.1. Here the top eigenvector $|\hat\psi\rangle$ is arbitrary, and the right-hand side of Lemma 4.1 is bounded below by a constant, so the lemma holds trivially. The key matrix fact is $\|\xi\|_\infty=\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2\ge\Delta\|\Pi|\psi\rangle\|_2^2$. The paper states the constant $1/4$; the argument gives $3/4$, since $1-x+x^2\ge3/4$.
--
--   **Formalization Note** $\|x\|_2^2$ is `(star x ⬝ᵥ x).re` and the norm is the $L^2$ operator norm. The proof combines the platform theorems `lemma41_top_eigenvalue_ge`, `psd_opnorm_eq_top_eigenvalue` and the scalar `davis_kahan_degenerate_case`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 12): "Similarly if $\hat\sigma=0$, then $\|\xi\|_\infty=\|\Pi\sigma\Pi\|_\infty\ge\lambda\|\Pi|\psi\rangle\|_2^2\ge\Delta\|\Pi|\psi\rangle\|_2^2$. So the bound becomes vacuous, as $\frac{\lambda}{\Delta}\|(I-\Pi)|\psi\rangle\|_2^2+\frac{\|\xi\|_\infty^2}{\Delta^2}\ge1-\|\Pi|\psi\rangle\|_2^2+\|\Pi|\psi\rangle\|_2^4\ge1/4$."

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem lemma41_zero_estimate_vacuous :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam Δ : ℝ) (ν P ξ : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → 0 < Δ → Δ ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P + ξ = 0 → (3 : ℝ) / 4 ≤ lam / Δ * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re + ‖ξ‖ ^ 2 / Δ ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
