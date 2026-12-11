-- Prove2me | Theorems.hex_e9.hex_7f.Thm_MFInterchange_proposition_B_4
-- name    : MFInterchange.proposition_B_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:37.787849+00:00
-- url     : https://prove2.me/theorems/e97f7198-59db-5bff-9a71-b5a65ba23597
-- title:
--   Proposition B.4 — $\mathcal T(\Pi_\lambda)=\frac nd\sum_{\nu\in\lambda^-}\frac{\dim V^\lambda}{\dim V^\nu}\sum_{\mu\in\nu^+}\frac{\dim W^\nu}{\dim W^\mu}\Pi_\mu$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, every Gell-Mann family and $\lambda\in\Omega_{n,d}$: $\mathcal T(\Pi_\lambda)=\frac nd\sum_{\nu\in\lambda^-}\frac{\dim V^\lambda}{\dim V^\nu}\sum_{\mu\in\nu^+}\frac{\dim W^\nu}{\dim W^\mu}\Pi_\mu$, with $\mathcal T$ the Lie algebra twirl (2.25) (including $J^0_i=I/d$), $\lambda^-$ the diagrams of $\Omega_{n-1,d}$ obtained by removing a box from $\lambda$, and $\nu^+$ the diagrams of $\Omega_{n,d}$ obtained by adding a box to $\nu$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: λ⁻, ν⁺ by removing/adding a box → Young diagram inclusion ν ⊆ λ between Ω_{n−1,d} and Ω_{n,d}; reason: equivalent for diagrams whose sizes differ by one
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition B.4, p. 23

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition B.4** (arXiv:2610.01987v2, p. 23).
`T(Π_λ) = (n/d) ∑_{ν ∈ λ⁻} (dim V^λ / dim V^ν) ∑_{μ ∈ ν⁺} (dim W^ν / dim W^μ) Π_μ`. -/
theorem proposition_B_4 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (lam : Omega d n) :
    twirl G (Pi lam) = ((n : ℂ) / d) • ∑ ν ∈ minusSet lam, ((dimV lam : ℂ) / (dimV ν : ℂ)) •
      ∑ μ ∈ plusSet n ν, ((dimW ν : ℂ) / (dimW μ : ℂ)) • Pi μ := by sorry

end MFInterchange
