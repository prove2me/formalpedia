-- Prove2me | Theorems.hex_e5.hex_d6.Thm_MFInterchange_lemma_C_5
-- name    : MFInterchange.lemma_C_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:36.037953+00:00
-- url     : https://prove2.me/theorems/e5d6e61a-b944-58fe-8a9d-608342446f29
-- title:
--   Lemma C.5 — $n^{-c}e^{nf_\beta(x_\lambda)}\le\pi_\beta(\lambda)\le n^ce^{nf_\beta(x_\lambda)}$ uniformly in $\lambda$, $f_\beta=F_\beta-\max F_\beta$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge2$ and $\beta>0$ there is $c>0$ such that for all $n\ge2$ and $\lambda\in\Omega_{n,d}$: $n^{-c}e^{n(F_\beta(x_\lambda)-F_0)}\le\pi_\beta(\lambda)\le n^ce^{n(F_\beta(x_\lambda)-F_0)}$ and $|\log\pi_\beta(\lambda)-n(F_\beta(x_\lambda)-F_0)|\le c\log n$, where $F_0=\max_{x\in\Delta^\downarrow_d}F_\beta(x)$.
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - reading: "for fixed d and β, uniformly in λ" (the proof: "for all sufficiently large n") → ∃ c > 0 after d and β, the bounds for every n ≥ 2; reason: equivalent to the eventual form: for the finitely many n below a threshold, c can be enlarged since π_β(λ) > 0 and log n > 0 for n ≥ 2; n = 1 is excluded as n^{±c} = 1 there (standing n ≥ 2)
--   - encoding: F_0 = max over Δ↓_d → sSup of F_β over Δ↓_d; reason: F_β is continuous on the non-empty compact Δ↓_d, so the supremum is attained
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma C.5, p. 27

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma C.5** (arXiv:2610.01987v2, p. 27). For fixed `d, β` there is `c` with
`n^{−c} e^{n f_β(x_λ)} ≤ π_β(λ) ≤ n^c e^{n f_β(x_λ)}`, `f_β = F_β − F_0`, `F_0 = max_{Δ↓_d} F_β`,
uniformly in `λ`; equivalently `log π_β(λ) = n(F_β(x_λ) − F_0) + O_{β,d}(log n)`. -/
theorem lemma_C_5 (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ lam : Omega d n,
      (n : ℝ) ^ (-c) * Real.exp (n * (Fβ β (xOf lam) - F0 d β)) ≤ piβ β lam ∧
      piβ β lam ≤ (n : ℝ) ^ c * Real.exp (n * (Fβ β (xOf lam) - F0 d β)) ∧
      |Real.log (piβ β lam) - n * (Fβ β (xOf lam) - F0 d β)| ≤ c * Real.log n := by sorry

end MFInterchange
