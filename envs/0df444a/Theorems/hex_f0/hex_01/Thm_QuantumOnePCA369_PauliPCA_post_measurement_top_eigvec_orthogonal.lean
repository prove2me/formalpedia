-- Prove2me | Theorems.hex_f0.hex_01.Thm_QuantumOnePCA369_PauliPCA_post_measurement_top_eigvec_orthogonal
-- name    : QuantumOnePCA369.PauliPCA.post_measurement_top_eigvec_orthogonal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:27:41.404922+00:00
-- url     : https://prove2.me/theorems/f00165d3-9d72-5b9b-9fd6-0fc20c274c32
-- title:
--   Mixed states: top eigenvector of $\rho_s$ can be orthogonal to $\psi_s$
-- statement:
--   There is a two-qubit density matrix $\rho$ in the spiked form of Lemma 4.1 whose post-measurement block on prefix $s=0$ has a top eigenvector orthogonal to the corresponding piece of the spike.
--
--   Precisely, there exist $\rho,\nu\in\mathbb C^{4\times4}$ (indexed by $\{0,1\}^2$), a vector $|\psi\rangle$, a weight $\lambda\in\mathbb R$, a unit vector $v\in\mathbb C^2$ and $\mu\in\mathbb R$ such that:
--
--   1. $\rho\succeq0$ and $\mathrm{tr}\,\rho=1$;
--   2. $\langle\psi|\psi\rangle=1$, $\nu\succeq0$, $\langle\psi|\nu|\psi\rangle=0$ and $\rho=\lambda|\psi\rangle\langle\psi|+\nu$;
--   3. the spectral tolerance is $\lambda-\|\nu\|_\infty\ge\tfrac15$;
--   4. the prefix piece $|\psi_0\rangle=(\langle0|\otimes I)|\psi\rangle$ is nonzero;
--   5. $v$ is a top eigenvector of the block $\rho_0=(\langle0|\otimes I)\rho(|0\rangle\otimes I)$: $\rho_0v=\mu v$ and $\langle w|\rho_0|w\rangle\le\mu\langle w|w\rangle$ for all $w$;
--   6. $\langle\psi_0|v\rangle=0$.
--
--   The example is $|\psi\rangle=\tfrac35|00\rangle+\tfrac45|11\rangle$, $\lambda=\tfrac35$ and $\nu=\tfrac25|01\rangle\langle01|$. Then $\rho_0=\mathrm{diag}(\tfrac{27}{125},\tfrac25)$, whose top eigenvector $v=|1\rangle$ is orthogonal to $|\psi_0\rangle=\tfrac35|0\rangle$.
--
--   This makes concrete the paper's observation that for mixed states one cannot recover $|\psi_s\rangle$ from the top eigenvectors of the post-measurement blocks. It is the reason the algorithm maintains a $k$-dimensional subspace $\Pi_s$ at every prefix rather than a single vector.
--
--   **Formalization Note** The block $\rho_0$ is the $2\times2$ matrix $(i,j)\mapsto\rho_{(0,i),(0,j)}$. The norm is the $L^2$ operator norm. The bound $\|\nu\|_\infty\le\tfrac25$ uses the platform theorem `hermitian_opnorm_le_of_rayleigh`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 1.1 "Our Techniques" (p. 3): "However, this is no longer true when $\rho$ is mixed: in fact, after some basis measurements, the resulting post-measurement state can have a top eigenvector that is completely orthogonal to $|\psi_s\rangle$. In particular, even if we are given the exact top eigenvectors of $\rho_{s0}$ and $\rho_{s1}$, we cannot in general hope to obtain a good approximation to $|\psi_s\rangle$." Here $\rho_s$ is the unnormalized post-measurement state for prefix $s$, i.e. $(\langle s|\otimes I)\rho(|s\rangle\otimes I)$, and $|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle$.

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem post_measurement_top_eigvec_orthogonal :
    ∃ (ρ ν : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : Fin 2 × Fin 2 → ℂ) (lam : ℝ) (v : Fin 2 → ℂ) (μ : ℝ), ρ.PosSemidef ∧ ρ.trace = 1 ∧ star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ ρ = (lam : ℂ) • vecMulVec ψ (star ψ) + ν ∧ 1 / 5 ≤ lam - ‖ν‖ ∧ (fun i => ψ (0, i)) ≠ 0 ∧ star v ⬝ᵥ v = 1 ∧ (Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = (μ : ℂ) • v ∧ (∀ w : Fin 2 → ℂ, (star w ⬝ᵥ ((Matrix.of fun i j => ρ (0, i) (0, j) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w)).re ≤ μ * (star w ⬝ᵥ w).re) ∧ star (fun i => ψ (0, i)) ⬝ᵥ v = 0 := by sorry

end QuantumOnePCA369.PauliPCA
