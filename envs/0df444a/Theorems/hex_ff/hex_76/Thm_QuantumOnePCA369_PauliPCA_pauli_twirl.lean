-- Prove2me | Theorems.hex_ff.hex_76.Thm_QuantumOnePCA369_PauliPCA_pauli_twirl
-- name    : QuantumOnePCA369.PauliPCA.pauli_twirl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:55:22.62038+00:00
-- url     : https://prove2.me/theorems/ff76db18-2559-5015-a5fa-4a99f654792c
-- title:
--   Pauli twirling identity $\sum_{x,z}\sigma_{x,z}Y\sigma_{x,z}=2^m\mathrm{tr}(Y)I$ (proof of Lemma 3.6)
-- statement:
--   Let $\sigma_{x,z}=i^{x\cdot z}\bigotimes_{j=1}^mX^{x_j}Z^{z_j}$, $x,z\in\{0,1\}^m$, be the $m$-qubit Pauli matrices. Then:
--
--   1. (Twirling identity) For every $2^m\times2^m$ matrix $Y$,
--   $$\sum_{x,z\in\{0,1\}^m}\sigma_{x,z}\,Y\,\sigma_{x,z}=2^m\operatorname{tr}(Y)\,I .$$
--   2. Every $\sigma_{x,z}$ is Hermitian and squares to the identity: $\sigma_{x,z}^\dagger=\sigma_{x,z}$ and $\sigma_{x,z}^2=I$.
--
--   The twirling identity is used twice in the proof of Lemma 3.6, the second-moment bound of Algorithm 3. There, with $Y=\tilde U_s\tilde U_s^\dagger$, it gives $\sum_x\mathbb E[\pi_s(x)^2]=\frac1{2^{n-\ell}}\tilde U_s^\dagger\big(\sum_{x,z}\sigma_{x,z}\tilde U_s\tilde U_s^\dagger\sigma_{x,z}\big)\tilde U_s=\operatorname{tr}(\tilde U_s\tilde U_s^\dagger)I_{k_0}$. The second item makes the measurement outcomes $\pm1$-valued observables.
--
--   **Formalization Note** $\sigma_{x,z}$ is the platform definition `pauli x z`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "By the twirling identity, $\sum_x\mathbb E[\pi_s(x)^2]=\frac1{2^{n-\ell}}\tilde U_s^\dagger\big(\sum_{x,z}\sigma_{x,z}\tilde U_s\tilde U_s^\dagger\sigma_{x,z}\big)\tilde U_s=\operatorname{tr}(\tilde U_s\tilde U_s^\dagger)I_{k_0}$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem pauli_twirl :
    ∀ {m : ℕ} (Y : Matrix (Bits m) (Bits m) ℂ),
      (∑ x : Bits m, ∑ z : Bits m, pauli x z * Y * pauli x z = ((2 : ℂ) ^ m * Y.trace) • 1) ∧
      ∀ x z : Bits m, (pauli x z).conjTranspose = pauli x z ∧ pauli x z * pauli x z = 1 := by sorry

end QuantumOnePCA369.PauliPCA
