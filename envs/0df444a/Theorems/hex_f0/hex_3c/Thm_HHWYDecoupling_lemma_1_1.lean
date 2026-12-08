-- Prove2me | Theorems.hex_f0.hex_3c.Thm_HHWYDecoupling_lemma_1_1
-- name    : HHWYDecoupling.lemma_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:59.071281+00:00
-- url     : https://prove2.me/theorems/f03c507b-60de-5541-9231-097b940f36cb
-- title:
--   Lemma 1.1 (Sufficiency of decoupling from environment) — $\|\Psi^{RE^n}-\pi^R\otimes\phi^{E^n}\|_1\le\epsilon$ gives a decoder with fidelity $\ge1-\epsilon$
-- statement:
--   Let $V_{\mathcal N}:A'\to B\otimes E$ be a Stinespring extension of a channel $\mathcal N^{A'\to B}$ (finite-dimensional $A',B,E$), $n\in\mathbb N$, and $R$ a space of dimension $K\ge1$. Let $|\Psi\rangle^{RA'^n}$ be any unit vector (the encoding), $|\Psi\rangle^{RB^nE^n}=(1^R\otimes V_{\mathcal N}^{\otimes n})|\Psi\rangle^{RA'^n}$, and $\phi^{E^n}$ any density matrix. If
--   $$\big\|\Psi^{RE^n}-\pi^R\otimes\phi^{E^n}\big\|_1\le\epsilon,\qquad(2)$$
--   with $\pi^R=1^R/K$, then there is a decoding channel $\mathcal D^{B^n\to\hat R}$ such that $(\Psi,\mathcal D)$ is a code with
--   $$\big\langle\Phi\big|(1^R\otimes\mathcal D\circ\mathcal N^{\otimes n})(\Psi^{RA'^n})\big|\Phi\big\rangle\ge1-\epsilon,$$
--   where $|\Phi\rangle^{R\hat R}$ is maximally entangled of dimension $K$.
--
--   Differences from the source:
--   - generalization: $|R|=2^{nQ}$ and $n$ channel uses → any $K\ge1$ and any $n\in\mathbb N$; reason: the proof (Appendix, p. 11) uses no property of $|R|$ or $n$; $K=\lceil2^{nQ}\rceil$, $n\ge1$ gives the paper's $(Q,n,\epsilon)$ code
--   - encoding: decoding channel $\mathcal D^{B^n\to\hat R}$ → a Stinespring isometry $W:B^n\to\hat R\otimes\mathbb C^m$ for some $m$, $\mathcal D=\mathrm{Tr}_{\mathbb C^m}W(\cdot)W^\dagger$; reason: p. 2: a linear map is a channel iff it has a Stinespring extension; every finite environment is $\mathbb C^m$; same decoders
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Lemma 1.1, p. 3

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_c0.hex_00.Def_HHWYDecoupling_Code

open Matrix
open scoped Kronecker

namespace HHWYDecoupling

/-- **Lemma 1.1 (Sufficiency of decoupling from environment)**, arXiv:quant-ph/0702005v2, p. 3.
Let `V_N : A′ → B ⊗ E` be a Stinespring extension of the channel `N`, `n` a block length, `R` a
space of dimension `K ≥ 1` (the paper's `2^{nQ}`), `|Ψ⟩^{RA′^n}` any unit vector (the encoding),
`|Ψ⟩^{RB^nE^n} = (1^R ⊗ V_N^{⊗n})|Ψ⟩^{RA′^n}` and `ϕ^{E^n}` any density matrix. If
`‖Ψ^{RE^n} − π^R ⊗ ϕ^{E^n}‖₁ ≤ ε` (2), then there is a decoding channel `D^{B^n→R̂}` (given by a
Stinespring isometry `W : B^n → R̂ ⊗ ℂ^m`) such that `(Ψ, D)` is a `(Q, n, ε)` entanglement
generation code: `⟨Φ|(1^R ⊗ D ∘ N^{⊗n})(Ψ)|Φ⟩ ≥ 1 − ε`. -/
theorem lemma_1_1 {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (VN : Matrix (β × ε) α ℂ) (hVN : IsIsometry VN) (n K : ℕ) (hK : 0 < K)
    (Ψ : Fin K × (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (ϕE : Matrix (Fin n → ε) (Fin n → ε) ℂ) (hϕE : QAlgorithms.IsDensityMatrix ϕE) (eps : ℝ)
    (hdec : WildeQIT.traceNorm
        (traceMid (ketbra (((1 : Matrix (Fin K) (Fin K) ℂ) ⊗ₖ isoPow n VN) *ᵥ Ψ)) -
          (((K : ℂ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ)) ⊗ₖ ϕE)) ≤ eps) :
    ∃ (m : ℕ) (W : Matrix (Fin K × Fin m) (Fin n → β) ℂ), IsEGCode VN n K eps Ψ m W := by sorry

end HHWYDecoupling
