-- Prove2me | Theorems.hex_ec.hex_01.Thm_FermiLeeYang_theorem_2
-- name    : FermiLeeYang.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:57.73279+00:00
-- url     : https://prove2.me/theorems/ec0112d1-b8ef-5f16-b4d2-54d3371480eb
-- title:
--   Theorem 2 — Lee-Yang theorem for fermions: every zero of $\mathcal Z(h)$ has $-\lambda_{\max}(A)\le\mathrm{Re}\,h\le0$, and $\mathrm{Re}\,h=0$ when $A=0$
-- statement:
--   Let $H=H_0+V$ be a fermionic Lee-Yang Hamiltonian (Definition 1: $A=A^\dagger\succeq0$, $B=-B^T$, finitely many $U_k\ge0$, $r_k,s_k\in\mathcal Q$) on $N$ modes and $\beta>0$. Every complex zero $h$ of $\mathcal Z(h)=\mathrm{Tr}\exp(-\beta(H+h\sum_in_i))$ satisfies $-\lambda_{\max}(A)\le\mathrm{Re}\,h\le0$. If $A=0$, every zero satisfies $\mathrm{Re}\,h=0$.
--
--   Differences from the source:
--   - encoding: inverse temperature β, never stated → β : ℝ with 0 < β, every such β; reason: the paper uses β only as an inverse temperature with ϵ = β/M > 0 (p. 9); every positive β is covered
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
--   - encoding: r_k, s_k ∈ 𝒬, finitely many terms → QOp N records a sign and an orthonormal pair (v, w) (star v ⬝ᵥ v = 1, star w ⬝ᵥ w = 1, star v ⬝ᵥ w = 0); the terms are indexed by Fin K, K = 0 allowed; reason: same set 𝒬; different terms use unrelated pairs as in the paper
--   - encoding: λmax(A) → the supremum of the eigenvalues of the Hermitian matrix A (0 for N = 0); reason: for N = 0 there is no element of 𝒬 and 𝒵 ≡ 1, so the convention changes no instance
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Theorem 2, p. 3

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Theorem 2** (Lee-Yang theorem for fermions). For every Hamiltonian `H` of Definition 1 and every
inverse temperature `β > 0`, every complex zero `h` of `𝒵(h) = Tr exp(−β(H + h Σ_i n_i))` satisfies
`−λ_max(A) ≤ Re h ≤ 0`; when `A = 0` every zero lies on the imaginary axis
(arXiv:2609.23942v2, Theorem 2, p. 3). -/
theorem theorem_2 {N : ℕ} (d : LYHam N) (β : ℝ) (hβ : 0 < β) :
    (∀ h : ℂ, partitionFn β d.H (totalNum N) h = 0 →
        -lamMax d.A_psd.1 ≤ h.re ∧ h.re ≤ 0) ∧
    (d.A = 0 → ∀ h : ℂ, partitionFn β d.H (totalNum N) h = 0 → h.re = 0) := by sorry

end FermiLeeYang
