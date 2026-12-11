-- Prove2me | Theorems.hex_ea.hex_3c.Thm_MFInterchange_lemma_C_2
-- name    : MFInterchange.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:29.398188+00:00
-- url     : https://prove2.me/theorems/ea3cb4b2-753d-5c70-b57d-0b14fb129cc5
-- title:
--   Lemma C.2 — $H$ acts on $V^\lambda\otimes W^\lambda$ as $E_\lambda=\frac1{2n}(-\sum\lambda_i^2+\sum(2i-1)\lambda_i)$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$ and every $\lambda\in\Omega_{n,d}$ (row lengths $\lambda_1\ge\dots\ge\lambda_d\ge0$, zero rows allowed), the interchange Hamiltonian $H=-\frac1n\sum_{1\le i<j\le n}T_{ij}$ satisfies $H\Pi_\lambda=E_\lambda\Pi_\lambda$ with $E_\lambda=\frac1{2n}\big(-\sum_{i=1}^d\lambda_i^2+\sum_{i=1}^d(2i-1)\lambda_i\big)$, i.e. $H$ acts on the Schur–Weyl block $V^\lambda\otimes W^\lambda$ as the scalar $E_\lambda$.
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma C.2, p. 26

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma C.2** (arXiv:2610.01987v2, p. 26). `H = −(1/n) ∑_{i<j} T_ij` acts on the Schur–Weyl
block `V^λ ⊗ W^λ` as the scalar `E_λ = (1/2n)(−∑ λ_i² + ∑ (2i−1) λ_i)`. -/
theorem lemma_C_2 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (lam : Omega d n) :
    Ham d n * Pi lam = (energy lam : ℂ) • Pi lam := by sorry

end MFInterchange
