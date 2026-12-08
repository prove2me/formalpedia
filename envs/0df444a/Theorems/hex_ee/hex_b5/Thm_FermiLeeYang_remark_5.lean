-- Prove2me | Theorems.hex_ee.hex_b5.Thm_FermiLeeYang_remark_5
-- name    : FermiLeeYang.remark_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:10.885856+00:00
-- url     : https://prove2.me/theorems/eeb57974-2448-5d45-813b-bacdca8a75c9
-- title:
--   Remark 5 — Theorem 4 persists for products of nonzero scalars times quadratic exponentials with $W^\dagger\Gamma W\preceq\Gamma$
-- statement:
--   Let $M\ge1$ and, for each layer $m$, let finitely many pairs $(c_{m,j},K_{m,j})$ be given with $c_{m,j}\in\mathbb C\setminus\{0\}$ and $K_{m,j}$ a BdG-symmetric $2N\times2N$ complex matrix whose single-particle matrix $W=e^{K_{m,j}}$ satisfies $W^\dagger\Gamma W\preceq\Gamma$, $\Gamma=\mathrm{diag}(1_N,-1_N)$. Then for every $u$ with $|u_{i,m}|<1$ for all $i,m$: $\mathrm{Tr}\prod_m[(\prod_jc_{m,j}e^{\frac12\psi^\dagger K_{m,j}\psi})\prod_i(I-n_i+u_{i,m}n_i)]\ne0$.
--
--   Differences from the source:
--   - reading: 'each Fock-space factor e^{−ϵH₀} may be replaced by a product of exponentials of possibly non-Hermitian quadratic fermion operators which satisfy the above inequality' → in every layer an arbitrary finite product of nonzero scalars times e^{½ψ†Kψ}, each K BdG-symmetric with Γ − (e^K)†Γe^K positive semidefinite; reason: Lemma 6's proof applies the remark to 'nonzero scalars times quadratic exponentials'; a quadratic operator is ½ψ†Kψ for a unique BdG-symmetric K, whose e^K is the W of the inequality; e^{−ϵH₀} = e^{−ϵTr A/2} e^{½ψ†(−ϵQ)ψ} is an instance
--   - encoding: products over layers and modes → left to right in increasing m; field factors in increasing i; reason: as in Theorem 4
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Remark 5, p. 11

import Definitions.hex_9a.hex_79.Def_FermiLeeYang_Trotter
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Remark 5.** The zero-freeness of Theorem 4 persists when each Fock-space factor `e^{−ϵH₀}` is
replaced by a product of nonzero scalars times exponentials `e^{½ψ†Kψ}` of (possibly non-Hermitian)
quadratic fermion operators whose single-particle matrices `W = e^K` satisfy `W†ΓW ⪯ Γ`: for every
`M ≥ 1`, every choice of such factors in every layer and every `u` in the open unit polydisc,
`Tr Π_m [(Π_j c_{m,j} e^{½ψ†K_{m,j}ψ}) Π_i (I − n_i + u_{i,m} n_i)] ≠ 0`
(arXiv:2609.23942v2, Remark 5, p. 11). -/
theorem remark_5 {N : ℕ} (M : ℕ) (hM : 1 ≤ M)
    (fac : Fin M → List (ℂ × Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ))
    (hfac : ∀ m, ∀ p ∈ fac m, p.1 ≠ 0 ∧ IsBdGSymm p.2 ∧
      (gammaMetric N - (NormedSpace.exp p.2)ᴴ * gammaMetric N * NormedSpace.exp p.2).PosSemidef)
    (u : Fin N → Fin M → ℂ) (hu : ∀ i m, ‖u i m‖ < 1) :
    (((List.finRange M).map fun m =>
        ((fac m).map fun p => p.1 • NormedSpace.exp (quad p.2)).prod *
          fieldFactor N (fun i => u i m)).prod).trace ≠ 0 := by sorry

end FermiLeeYang
