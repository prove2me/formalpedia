-- Prove2me | Theorems.hex_fd.hex_4b.Thm_QuantumOnePCA369_PauliPCA_cauchy_interlacing_compression
-- name    : QuantumOnePCA369.PauliPCA.cauchy_interlacing_compression
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:16:53.222062+00:00
-- url     : https://prove2.me/theorems/fd4baf4c-ef1a-548d-854f-27cd99e42229
-- title:
--   Cauchy interlacing: $\lambda_j(V^\dagger AV)\le\lambda_j(A)$ for isometries $V$
-- statement:
--   Let $A$ be an $N\times N$ complex Hermitian matrix and let $V\in\mathbb C^{N\times m}$ be an isometry ($V^\dagger V=I_m$). Write $\lambda_1\ge\lambda_2\ge\cdots$ for eigenvalues in decreasing order. Then for every $j\le\min(m,N)$,
--
--   $$\lambda_j(V^\dagger AV)\le\lambda_j(A).$$
--
--   Compressing a Hermitian matrix to a subspace can only lower each of its ordered eigenvalues. The paper compresses $\sigma$, $\nu$ and $\rho$ onto the subspaces $\tilde U_s$ and $\Pi$ throughout Section 4: the projected matrices in Lemma 4.1 and the block estimates $\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s$ in Lemma 4.3. This inequality relates their spectra to those of the uncompressed matrices.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$, so index `j` is $\lambda_{j+1}$. The isometry condition is `Vᴴ * V = 1`. The proof uses the platform theorem `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "Next, by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$", and proof of Lemma 4.3 (p. 15), where Lemma 4.2 is applied to the compressions $\hat\rho_s=\tilde U_s^\dagger(\langle s|\otimes I)\rho(|s\rangle\otimes I)\tilde U_s+\xi_s$; Cauchy's interlacing theorem for compressions (Horn–Johnson, Matrix Analysis, 2nd ed., Corollary 4.3.37).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem cauchy_interlacing_compression :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n m ℂ), Vᴴ * V = 1 → ∀ (hVA : (Vᴴ * A * V).IsHermitian) (j : ℕ) (hjm : j < Fintype.card m) (hjn : j < Fintype.card n), hVA.eigenvalues₀ ⟨j, hjm⟩ ≤ hA.eigenvalues₀ ⟨j, hjn⟩ := by sorry

end QuantumOnePCA369.PauliPCA
