-- Prove2me | Theorems.hex_f8.hex_99.Thm_QuantumOnePCA369_PauliPCA_pauli_basis_action
-- name    : QuantumOnePCA369.PauliPCA.pauli_basis_action
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:33:48.323278+00:00
-- url     : https://prove2.me/theorems/f899e0aa-5d1e-4730-b615-93fb828ef74d
-- title:
--   Eq. (1): $\sigma_{x,z}|y\rangle=i^{x\cdot z}(-1)^{z\cdot y}|y+x\rangle$
-- statement:
--   For $x,z\in\mathbb F_2^n$ let $\sigma_{x,z}=i^{x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$ be the $n$-qubit Pauli matrix, where the exponent $x\cdot z$ is the integer dot product read mod $4$. Then for every computational basis state $|y\rangle$, $y\in\mathbb F_2^n$,
--
--   $$\sigma_{x,z}\,|y\rangle=i^{x\cdot z}\,(-1)^{z\cdot y}\,|y+x\rangle,$$
--
--   where $z\cdot y$ is the dot product over $\mathbb F_2$ and $y+x$ is addition in $\mathbb F_2^n$.
--
--   This is eq. (1) of the Preliminaries: each Pauli matrix is a signed permutation of the computational basis, which is what lets the structured Pauli estimators of Section 3 be applied to vectors in $O(2^n)$ time without forming the matrices.
--
--   **Formalization Note** The statement uses the platform definitions `pauli`, `iPow`, `sgn`, `dot4` and `dot2` from `Def_QuantumOnePCA369_PauliPCA_Basic`; $|y\rangle$ is `Pi.single y 1`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 2 Preliminaries (p. 6), eq. (1): "We may alternatively parameterize the Pauli matrices by $\sigma_{x,z}:=i^{x\cdot z}\bigotimes_{j=1}^nX^{x_j}Z^{z_j}$, $x,z\in\mathbb F_2^n$. Here, in the exponent of $i$, the dot product $x\cdot z$ is taken in $\mathbb C^n$ (or mod 4). In this form, one may view the Pauli matrices as signed permutations; a useful computational fact is the following. $\sigma_{x,z}|y\rangle=i^{x\cdot z}(-1)^{z\cdot y}|y+x\rangle$. (1)"

import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_basis_action :
    ∀ {n : ℕ} (x z y : Bits n), (pauli x z) *ᵥ (Pi.single y 1) = (iPow (dot4 x z) * sgn (dot2 z y)) • Pi.single (y + x) 1 := by sorry

end QuantumOnePCA369.PauliPCA
