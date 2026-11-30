-- Prove2me | Theorems.hex_fd.hex_a7.Thm_QuantumOnePCA369_PauliPCA_pauli_commutation
-- name    : QuantumOnePCA369.PauliPCA.pauli_commutation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:35:57.85172+00:00
-- url     : https://prove2.me/theorems/fda7425a-8697-4a16-bd29-287ee5041727
-- title:
--   Pauli commutation: $\sigma_{x,z}\sigma_{x',z'}=(-1)^{z\cdot x'+z'\cdot x}\sigma_{x',z'}\sigma_{x,z}$
-- statement:
--   For all $x,z,x',z'\in\mathbb F_2^n$, the Pauli matrices $\sigma_{x,z}=i^{x\cdot z}\bigotimes_jX^{x_j}Z^{z_j}$ satisfy the commutation relation
--
--   $$\sigma_{x,z}\,\sigma_{x',z'}=(-1)^{\,z\cdot x'+z'\cdot x}\;\sigma_{x',z'}\,\sigma_{x,z}.$$
--
--   So two Paulis commute exactly when the symplectic form $\langle(x,z),(x',z')\rangle=z\cdot x'+z'\cdot x$ over $\mathbb F_2$ vanishes, and anticommute otherwise. This symplectic structure on the phase space $\mathbb F_2^n\oplus\mathbb F_2^n$ motivates the affine Pauli families $\{(x,Ax+c)\}$ with symmetric $A$ in §1.1.1. When $A$ is symmetric, $\langle(x,Ax),(x',Ax')\rangle=x\cdot Ax'+x'\cdot Ax=0$, so the linear part of the family consists of mutually commuting Paulis.
--
--   **Formalization Note** $\sigma_{x,z}$ is `pauli x z`, $(-1)^b$ is `sgn b`, and $z\cdot x'$ is the $\mathbb F_2$ dot product `dot2 z x'`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §1.1.1 Affine Pauli Sampling (p. 4): "It turns out that such a structured distribution comes precisely from the commutation structure of the Pauli matrices. ... In fact, one can observe that by the Pauli commutation relations, any unitarily equivalent family must implement translation along some basis"; Pauli parameterization $\sigma_{x,z}:=i^{x\cdot z}\bigotimes_jX^{x_j}Z^{z_j}$ (§2, p. 6).

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pauli_commutation :
    ∀ {n : ℕ} (x z x' z' : Bits n), pauli x z * pauli x' z' = sgn (dot2 z x' + dot2 z' x) • (pauli x' z' * pauli x z) := by sorry

end QuantumOnePCA369.PauliPCA
