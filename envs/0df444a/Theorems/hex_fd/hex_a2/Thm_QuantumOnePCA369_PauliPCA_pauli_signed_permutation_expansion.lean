-- Prove2me | Theorems.hex_fd.hex_a2.Thm_QuantumOnePCA369_PauliPCA_pauli_signed_permutation_expansion
-- name    : QuantumOnePCA369.PauliPCA.pauli_signed_permutation_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:14:32.76559+00:00
-- url     : https://prove2.me/theorems/fda25460-991c-5f64-9006-a580fac4fe5b
-- title:
--   $\sigma_{x,z}=\sum_yi^{x\cdot z}(-1)^{z\cdot y}|y+x\rangle\langle y|$ (Lemma 3.3)
-- statement:
--   For all $x,z\in\mathbb F_2^n$, the Pauli matrix $\sigma_{x,z}=i^{x\cdot z}\bigotimes_jX^{x_j}Z^{z_j}$ expands as a phased permutation matrix:
--
--   $$\sigma_{x,z}=\sum_{y\in\mathbb F_2^n}i^{x\cdot z}\,(-1)^{z\cdot y}\,|y+x\rangle\langle y| .$$
--
--   This is the expansion used at the start of the proof of Lemma 3.3 (with $z=A_rx+c_r$). Combined with linearity, it expresses the projected Pauli $\tilde U_s^\dagger\sigma_{x,A_rx+c_r}\tilde U_s$ as a convolution over $\mathbb F_2^{n-\ell}$, which Algorithm 2 evaluates with fast Walsh–Hadamard transforms.
--
--   **Formalization Note** Uses the platform definitions `pauli`, `iPow`, `sgn`, `dot4`, `dot2`; $|y+x\rangle\langle y|$ is `vecMulVec (Pi.single (y + x) 1) (Pi.single y 1)`. The proof imports the proved theorem `pauli_basis_action` (eq. (1)).
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.3 (p. 9): "Expand the Pauli matrix via (1). $\sigma_{x,A_rx+c_r}=\sum_yi^{x\cdot(A_rx+c_r)}(-1)^{y\cdot(A_rx+c_r)}|y+x\rangle\langle y|$"; Section 2 (p. 6): "one may view the Pauli matrices as signed permutations".

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_signed_permutation_expansion :
    ∀ {n : ℕ} (x z : Bits n), pauli x z = ∑ y : Bits n, (iPow (dot4 x z) * sgn (dot2 z y)) • vecMulVec (Pi.single (y + x) (1 : ℂ)) (Pi.single y (1 : ℂ)) := by sorry

end QuantumOnePCA369.PauliPCA
