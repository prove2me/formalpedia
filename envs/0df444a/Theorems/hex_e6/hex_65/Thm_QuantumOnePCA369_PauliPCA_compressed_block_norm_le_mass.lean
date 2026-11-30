-- Prove2me | Theorems.hex_e6.hex_65.Thm_QuantumOnePCA369_PauliPCA_compressed_block_norm_le_mass
-- name    : QuantumOnePCA369.PauliPCA.compressed_block_norm_le_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:10:00.973697+00:00
-- url     : https://prove2.me/theorems/e665ab01-f539-5f41-be4d-f9fa4420b0ae
-- title:
--   $\|(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|_\infty^2\le\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)^2$ (proof of Lemma 3.6)
-- statement:
--   Let $\rho\succeq0$ be a positive semidefinite $2^n\times2^n$ matrix, let $s\in\{0,1\}^\ell$ be a prefix, and let $\tilde U_s$ be an isometry ($\tilde U_s^\dagger\tilde U_s=I$) on the remaining $m$ qubits. Write
--   $$N_s=(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)=\tilde U_s^\dagger\,(\langle s|\otimes I)\rho(|s\rangle\otimes I)\,\tilde U_s$$
--   for the compressed block. Then
--   $$\|N_s\|_\infty\le\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\rho\big)\qquad\text{and}\qquad\|N_s^2\|_\infty\le\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\rho\big)^2 .$$
--
--   This is the final estimate in the proof of Lemma 3.6, used to bound the squared mean of a round estimate: "by Hermiticity, $\|\mathbb E[\hat\rho^{(r)}]^2\|_\infty=\|(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|_\infty^2\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2$".
--
--   **Formalization Note** The block is `prefixBlock ℓ m ρ s`, the prefix mass is `prefixMass ℓ m ρ s`, and `opNorm` is the spectral norm.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "To conclude, use a triangle inequality and note that by Hermiticity, $\|\mathbb E[\hat\rho^{(r)}]^2\|_\infty=\|(\langle s|\otimes\tilde U_s^\dagger)\rho(|s\rangle\otimes\tilde U_s)\|_\infty^2\le\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)^2$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem compressed_block_norm_le_mass :
    ∀ {n ℓ m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (Bits n) (Bits n) ℂ) (U : Matrix (Bits m) κ ℂ) (s : Bits ℓ),
      ρ.PosSemidef → IsIsometry U →
      opNorm (U.conjTranspose * prefixBlock ℓ m ρ s * U) ≤ prefixMass ℓ m ρ s ∧
        opNorm ((U.conjTranspose * prefixBlock ℓ m ρ s * U) * (U.conjTranspose * prefixBlock ℓ m ρ s * U))
          ≤ prefixMass ℓ m ρ s ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
