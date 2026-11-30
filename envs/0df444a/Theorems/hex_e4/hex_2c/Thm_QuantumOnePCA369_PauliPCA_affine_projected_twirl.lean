-- Prove2me | Theorems.hex_e4.hex_2c.Thm_QuantumOnePCA369_PauliPCA_affine_projected_twirl
-- name    : QuantumOnePCA369.PauliPCA.affine_projected_twirl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:31:34.242137+00:00
-- url     : https://prove2.me/theorems/e42c61c2-03c5-559f-ab49-7e1563ac49a3
-- title:
--   $\sum_x\mathbb E\,\pi(x)^2=\operatorname{tr}(UU^\dagger)\,U^\dagger U$ over random affine Paulis (proof of Lemma 3.6)
-- statement:
--   Let $m,k\ge0$ and let $U$ be a $2^m\times k$ complex matrix (rows indexed by $\mathbb F_2^m$). For a symmetric $A\in\mathrm{Sym}_m(\mathbb F_2)$ and $c\in\mathbb F_2^m$, let $\pi(x)=U^\dagger\sigma_{x,Ax+c}U$ be the projected Pauli operators. Then
--
--   $$\sum_{(A,c)}\ \sum_{x\in\mathbb F_2^m}\pi(x)^2=|\mathrm{Sym}_m(\mathbb F_2)|\,2^m\operatorname{tr}(UU^\dagger)\cdot U^\dagger U .$$
--
--   Equivalently, with $(A,c)$ uniform,
--
--   $$\sum_x\mathbb E[\pi(x)^2]=\operatorname{tr}(UU^\dagger)\,U^\dagger U ,$$
--
--   which equals $\operatorname{tr}(UU^\dagger)I_k$ when $U$ has orthonormal columns. This is the twirling step in the proof of Lemma 3.6. It evaluates the averaged squared projected Paulis that multiply the measurement-noise variance; with $\operatorname{tr}(UU^\dagger)=k_0\le2k$ it gives the factor $2k$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "Note that for fixed $x$, $Ax+c$ is uniform over $\mathbb F_2^{n-\ell}$. By the twirling identity, $\sum_x\mathbb E[\pi_s(x)^2]=\frac1{2^{n-\ell}}\tilde U_s^\dagger\Bigl(\sum_{x,z}\sigma_{x,z}\tilde U_s\tilde U_s^\dagger\sigma_{x,z}\Bigr)\tilde U_s=\operatorname{tr}(\tilde U_s\tilde U_s^\dagger)I_{k_0}$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem affine_projected_twirl :
    ∀ {m k : ℕ} (U : Matrix (Bits m) (Fin k) ℂ), ∑ q : SymF2 m × Bits m, ∑ x : Bits m, (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U) * (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U) = ((Fintype.card (SymF2 m) : ℂ) * 2 ^ m * (U * U.conjTranspose).trace) • (U.conjTranspose * U) := by sorry

end QuantumOnePCA369.PauliPCA
