-- Prove2me | Theorems.hex_e2.hex_df.Thm_QuantumOnePCA369_PauliPCA_padded_error_norm
-- name    : QuantumOnePCA369.PauliPCA.padded_error_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:42.92124+00:00
-- url     : https://prove2.me/theorems/e2df3504-f020-58c5-a575-ef41080f24f7
-- title:
--   $\|U\xi U^\dagger-\|\xi\|(I-UU^\dagger)\|\le\|\xi\|$ (proof of Lemma 4.3)
-- statement:
--   Let $U$ be an $N\times k$ complex matrix with orthonormal columns ($U^\dagger U=I_k$), and let $\Pi=UU^\dagger$ be the orthogonal projection onto its range. For every Hermitian $k\times k$ matrix $\xi$,
--
--   $$\bigl\|U\xi U^\dagger-\|\xi\|_\infty\,(I-\Pi)\bigr\|_\infty\ \le\ \|\xi\|_\infty .$$
--
--   In the proof of Lemma 4.3 this is the zeroth-layer step. The estimate $\hat\rho_\emptyset$ is lifted to the full space and padded by $-\|\xi_\emptyset\|(I-\tilde\Pi_\emptyset)$ on the orthogonal complement. The total perturbation then has spectral norm at most $\|\xi_\emptyset\|$, so the projected Davis–Kahan bound (Lemma 4.1) applies with noise level $\|\xi_\emptyset\|$.
--
--   **Formalization Note** The norm is the $\ell^2$ operator norm (`Matrix.Norms.L2Operator`); `Uᴴ` is the conjugate transpose.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 17): "At the zeroth layer, consider the $2^n\times2^n$ matrix $\hat\rho=\tilde U_\emptyset\hat\rho_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)=\tilde\Pi_\emptyset\rho\tilde\Pi_\emptyset+\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)$. Note that by construction ... $\|\tilde U_\emptyset\xi_\emptyset\tilde U_\emptyset^\dagger-\|\xi_\emptyset\|_\infty(I-\tilde\Pi_\emptyset)\|_\infty\le\|\xi_\emptyset\|_\infty$."

import Mathlib

open scoped Matrix.Norms.L2Operator
open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem padded_error_norm :
    ∀ {N k : ℕ} (U : Matrix (Fin N) (Fin k) ℂ), Uᴴ * U = 1 → ∀ (ξ : Matrix (Fin k) (Fin k) ℂ), ξ.IsHermitian → ‖U * ξ * Uᴴ - ((‖ξ‖ : ℂ)) • (1 - U * Uᴴ)‖ ≤ ‖ξ‖ := by sorry

end QuantumOnePCA369.PauliPCA
