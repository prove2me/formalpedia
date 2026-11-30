-- Prove2me | Theorems.hex_f1.hex_f2.Thm_QuantumOnePCA369_PauliPCA_prefix_mass_decomp
-- name    : QuantumOnePCA369.PauliPCA.prefix_mass_decomp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:03.597489+00:00
-- url     : https://prove2.me/theorems/f1f2fe45-989e-5376-bfd4-8e662940e1aa
-- title:
--   Prefix-mass decomposition $\mathrm{tr}(|s\rangle\langle s|\otimes I\rho)=\lambda\langle\psi_s|\tilde\Pi_s|\psi_s\rangle+\lambda\|(I-\tilde\Pi_s)\psi_s\|^2+\mathrm{tr}(|s\rangle\langle s|\otimes I\nu)$
-- statement:
--   Let $\rho$ be a $2^n\times2^n$ matrix, $|\psi\rangle\in\mathbb C^{2^n}$, $\lambda\in\mathbb R$, and put $\nu=\rho-\lambda|\psi\rangle\langle\psi|$. Fix a prefix $s\in\{0,1\}^\ell$ and write $|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle\in\mathbb C^{2^m}$ for the corresponding block of $\psi$. Let $\tilde U_s$ be an isometry ($\tilde U_s^\dagger\tilde U_s=I$) with $\tilde\Pi_s=\tilde U_s\tilde U_s^\dagger$. Then
--   $$\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\rho\big)=\lambda\langle\psi_s|\tilde\Pi_s|\psi_s\rangle+\lambda\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\operatorname{tr}\big((|s\rangle\langle s|\otimes I)\nu\big).$$
--
--   This identity splits the prefix mass of block $s$ into three parts: the signal mass kept by the current subspace, the signal mass already discarded, and the noise mass. It is the bookkeeping used to apply Lemma 4.2 blockwise in the proof of Lemma 4.3.
--
--   **Formalization Note** The prefix mass is `prefixMass ℓ m ρ s`, and the noise trace is the trace of `prefixBlock ℓ m ν s`. The identity is purely algebraic: no density, eigenvector or normalization hypotheses are needed.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "Also observe that $\operatorname{tr}(|s\rangle\langle s|\otimes I\rho)=\lambda\langle\psi_s|\tilde U_s\tilde U_s^\dagger|\psi_s\rangle+\lambda\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\operatorname{tr}(|s\rangle\langle s|\otimes I\nu)$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem prefix_mass_decomp :
    ∀ {n ℓ m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
      (ρ : Matrix (Bits n) (Bits n) ℂ) (ψ : Bits n → ℂ) (lam : ℝ) (U : Matrix (Bits m) κ ℂ)
      (s : Bits ℓ), IsIsometry U →
      prefixMass ℓ m ρ s =
        lam * (braket (fun y : Bits m => ψ (joinBits n s y))
            ((U * U.conjTranspose).mulVec (fun y : Bits m => ψ (joinBits n s y)))).re
        + lam * normSq2 ((1 - U * U.conjTranspose).mulVec (fun y : Bits m => ψ (joinBits n s y)))
        + (prefixBlock ℓ m (ρ - (lam : ℂ) • Matrix.vecMulVec ψ (star ψ)) s).trace.re := by sorry

end QuantumOnePCA369.PauliPCA
