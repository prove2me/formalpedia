-- Prove2me | Theorems.hex_ef.hex_a8.Thm_QuantumOnePCA369_PauliPCA_symmetric_family_commute
-- name    : QuantumOnePCA369.PauliPCA.symmetric_family_commute
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:42:01.710894+00:00
-- url     : https://prove2.me/theorems/efa80b60-1ecb-52d2-b94a-7b3b00368187
-- title:
--   Symmetric $A$: the Paulis $\sigma_{x,Ax}$ pairwise commute (§1.1.1)
-- statement:
--   Let $A\in\mathrm{Sym}_n(\mathbb F_2)$ be symmetric. Then the Paulis on the linear subspace $\{(x,Ax):x\in\mathbb F_2^n\}$ of phase space pairwise commute: for all $x,x'\in\mathbb F_2^n$,
--
--   $$\sigma_{x,Ax}\,\sigma_{x',Ax'}=\sigma_{x',Ax'}\,\sigma_{x,Ax}.$$
--
--   Equivalently, $\{(x,Ax)\}$ is an isotropic (in fact Lagrangian) subspace for the symplectic form $\langle(x,z),(x',z')\rangle=z\cdot x'+z'\cdot x$. This is the commutation structure behind the symmetric-$A$ affine families of §1.1.1: a commuting family is unitarily equivalent to the translations $\{\sigma_{x,0}\}$, which is why $\sigma_{x,Ax+c}$ factors as a diagonal times $\sigma_{x,0}$ times a diagonal.
--
--   **Formalization Note** $\sigma_{x,z}$ is `pauli x z` and $Ax$ is `A *ᵥ x` over `ZMod 2`. The proof uses the platform theorem `pauli_commutation`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), §1.1.1 Affine Pauli Sampling (p. 4): "It turns out that such a structured distribution comes precisely from the commutation structure of the Pauli matrices. ... The second observation is that if $A$ is forced to be symmetric, while the same two distributional properties remain, our affine space still admits an amenable decomposition; along $F$, the Pauli matrices now factor into a product of $\sigma_{x,0}$ with diagonals."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem symmetric_family_commute :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)), A.IsSymm → ∀ (x x' : Bits n), pauli x (A *ᵥ x) * pauli x' (A *ᵥ x') = pauli x' (A *ᵥ x') * pauli x (A *ᵥ x) := by sorry

end QuantumOnePCA369.PauliPCA
