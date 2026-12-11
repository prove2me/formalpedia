-- Prove2me | Theorems.hex_fa.hex_49.Thm_MFInterchange_lemma_C_1
-- name    : MFInterchange.lemma_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:41.799167+00:00
-- url     : https://prove2.me/theorems/fa49c807-c8ab-55d6-b48b-50f2f93ef143
-- title:
--   Lemma C.1 — $\dim\Pi_\lambda=\frac{n!}{\prod\lambda_i!}\frac{p_1}{p_2}$ and $\dim\Pi_\lambda=e^{nH(x_\lambda)}$ up to factors $(n+1)^d(n+d)^{\binom d2}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$ and $\lambda\in\Omega_{n,d}$: (a) $\mathrm{Tr}\,\Pi_\lambda=\frac{n!}{\lambda_1!\cdots\lambda_d!}\cdot\frac{\prod_{i<j}(\lambda_i-\lambda_j+j-i)^2}{\prod_{i<j}(j-i)\cdot\prod_{i=1}^d\prod_{r=1}^{d-i}(\lambda_i+r)}$ (C.4); (b) $\frac{e^{nH(x_\lambda)}}{(n+1)^d(n+d)^{\binom d2}}\le\mathrm{Tr}\,\Pi_\lambda\le(n+d)^{\binom d2}e^{nH(x_\lambda)}$, with $x_\lambda=\lambda/n$ and $H(x)=-\sum_ix_i\log x_i$ ($0\log0=0$).
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: dim(Π_λ) → Tr Π_λ; reason: the trace of an orthogonal projector is its rank
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma C.1, p. 25

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma C.1** (arXiv:2610.01987v2, p. 25). `dim Π_λ = (n!/(λ_1!⋯λ_d!)) p_1(λ;d)/p_2(λ;d)` (C.4),
and uniformly in `λ ∈ Ω_{n,d}`:
`e^{nH(x_λ)}/((n+1)^d (n+d)^{C(d,2)}) ≤ dim Π_λ ≤ (n+d)^{C(d,2)} e^{nH(x_λ)}` (C.6). -/
theorem lemma_C_1 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (lam : Omega d n) :
    Matrix.trace (Pi lam) =
      ((((n.factorial : ℝ) / ∏ i : Fin d, ((rows lam i).factorial : ℝ)) * p1p2 lam : ℝ) : ℂ) ∧
    Real.exp (n * entropy (xOf lam)) / (((n : ℝ) + 1) ^ d * ((n : ℝ) + d) ^ (d.choose 2)) ≤
      (Matrix.trace (Pi lam)).re ∧
    (Matrix.trace (Pi lam)).re ≤ ((n : ℝ) + d) ^ (d.choose 2) * Real.exp (n * entropy (xOf lam)) := by sorry

end MFInterchange
