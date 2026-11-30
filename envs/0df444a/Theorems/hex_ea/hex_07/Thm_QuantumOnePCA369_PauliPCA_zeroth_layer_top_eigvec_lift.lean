-- Prove2me | Theorems.hex_ea.hex_07.Thm_QuantumOnePCA369_PauliPCA_zeroth_layer_top_eigvec_lift
-- name    : QuantumOnePCA369.PauliPCA.zeroth_layer_top_eigvec_lift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:24.864141+00:00
-- url     : https://prove2.me/theorems/ea070ac4-2347-5b12-b940-fa5222980c37
-- title:
--   $\tilde U_\emptyset|v_\emptyset\rangle$ is a top eigenvector of $\tilde U_\emptyset\hat\rho_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|(I-\tilde\Pi_\emptyset)$ (Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{n\times m}$ be an isometry ($\tilde U^\dagger\tilde U=I_m$) with $\tilde\Pi=\tilde U\tilde U^\dagger$. Let $R\in\mathbb C^{m\times m}$ and let $v$ be a top eigenvector of $R$ with eigenvalue $\mu$, in the sense that
--
--   $$Rv=\mu v\qquad\text{and}\qquad \mathrm{Re}\,\langle u,Ru\rangle\le\mu\|u\|_2^2\ \text{ for all }u\in\mathbb C^m .$$
--
--   Let $c\in\mathbb R$ with $-c\le\mu$, and put
--
--   $$\hat\rho=\tilde U R\tilde U^\dagger-c\,(I-\tilde\Pi).$$
--
--   Then $\tilde Uv$ is a top eigenvector of $\hat\rho$ with the same eigenvalue:
--
--   1. $\hat\rho\,(\tilde Uv)=\mu\,\tilde Uv$;
--   2. $\mathrm{Re}\,\langle w,\hat\rho w\rangle\le\mu\|w\|_2^2$ for all $w\in\mathbb C^n$.
--
--   In the proof of Lemma 4.3, $R=\hat\rho_\emptyset=\tilde U_\emptyset^\dagger\rho\tilde U_\emptyset+\xi_\emptyset$ is the zeroth-layer estimate and $c=\|\xi_\emptyset\|_\infty$. Since $\tilde U_\emptyset^\dagger\rho\tilde U_\emptyset\succeq0$, the top eigenvalue of $R$ is at least $-\|\xi_\emptyset\|_\infty$, so the hypothesis $-c\le\mu$ holds. The lemma justifies that the output $|\hat\psi\rangle=\tilde U_\emptyset|v_\emptyset\rangle$ of Algorithm 4 is a top eigenvector of the padded $2^n\times2^n$ matrix $\hat\rho$, to which Lemma 4.1 is then applied.
--
--   **Formalization Note** Inner products are written as `star w ⬝ᵥ (M *ᵥ w)`; the top-eigenvector property is stated through the Rayleigh quotient.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "At the zeroth layer, consider the $2^n\times2^n$ matrix $\hat\rho=\tilde U_\emptyset\hat\rho_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)=\tilde\Pi_\emptyset\rho\tilde\Pi_\emptyset+\tilde U_\emptyset\xi_\emptyset\tilde U^\dagger_\emptyset-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)$. Note that by construction, $|\hat\psi\rangle=\tilde U_\emptyset|v_\emptyset\rangle$ is a top eigenvector of $\hat\rho$". (Algorithm 4, line 15: $|v_\emptyset\rangle$ is the top unit eigenvector of $\hat\rho_\emptyset$.)

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem zeroth_layer_top_eigvec_lift :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (Ut : Matrix n m ℂ), Utᴴ * Ut = 1 → ∀ (R : Matrix m m ℂ) (v : m → ℂ) (μ c : ℝ), R *ᵥ v = (μ : ℂ) • v → (∀ u : m → ℂ, (star u ⬝ᵥ (R *ᵥ u)).re ≤ μ * (star u ⬝ᵥ u).re) → -c ≤ μ → (Ut * R * Utᴴ - (c : ℂ) • (1 - Ut * Utᴴ)) *ᵥ (Ut *ᵥ v) = (μ : ℂ) • (Ut *ᵥ v) ∧ ∀ w : n → ℂ, (star w ⬝ᵥ ((Ut * R * Utᴴ - (c : ℂ) • (1 - Ut * Utᴴ)) *ᵥ w)).re ≤ μ * (star w ⬝ᵥ w).re := by sorry

end QuantumOnePCA369.PauliPCA
