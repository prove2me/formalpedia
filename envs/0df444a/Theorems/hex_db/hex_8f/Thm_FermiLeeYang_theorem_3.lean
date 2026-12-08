-- Prove2me | Theorems.hex_db.hex_8f.Thm_FermiLeeYang_theorem_3
-- name    : FermiLeeYang.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:57.586039+00:00
-- url     : https://prove2.me/theorems/db8f4bc1-285c-5350-a066-bb6a1dc0a0ac
-- title:
--   Theorem 3 (first sentence) — $H+h\sum_in_i$, $h>0$, has a nondegenerate ground state and a spectral gap at least $h/8$
-- statement:
--   For every fermionic Lee-Yang Hamiltonian $H$ (Definition 1) on $N$ modes and every real $h>0$, the Hermitian operator $H+h\sum_in_i$ has a nondegenerate ground state, and every other eigenvalue is at least $E_0+h/8$, where $E_0$ is the ground-state energy.
--
--   Differences from the source:
--   - reading: Theorem 3's second sentence: an efficient quantum algorithm, time poly(N, ‖H‖op, 1/ϵ), for the ground-state energy → not formalized; this item is the first sentence; reason: excluded from the plan (vetoes V2/V3: no computational model, input access or success probability is fixed, and the proof is deferred to [RT26]); recorded in audit/paper_statement_map.json excluded_results
--   - reading: 'a spectral gap of at least h/8 above the ground state' → HasGroundGap (H + h·Σ n_i) (h/8): a simple lowest eigenvalue E₀, and every eigenvector with eigenvalue below E₀ + h/8 is a multiple of the ground state; reason: the gap above the ground state is E₁ − E₀ with eigenvalues counted with multiplicity, so it excludes a degenerate ground state
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
--   - encoding: r_k, s_k ∈ 𝒬, finitely many terms → QOp N records a sign and an orthonormal pair (v, w) (star v ⬝ᵥ v = 1, star w ⬝ᵥ w = 1, star v ⬝ᵥ w = 0); the terms are indexed by Fin K, K = 0 allowed; reason: same set 𝒬; different terms use unrelated pairs as in the paper
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Theorem 3, p. 3

import Definitions.hex_6a.hex_34.Def_FermiLeeYang_LYHam
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Theorem 3** (first sentence: field-induced gap). For every Hamiltonian `H` of Definition 1 and
every `h > 0`, `H + h Σ_i n_i` has a nondegenerate ground state and a spectral gap of at least `h/8`
above it (arXiv:2609.23942v2, Theorem 3, p. 3). -/
theorem theorem_3 {N : ℕ} (d : LYHam N) (h : ℝ) (hh : 0 < h) :
    HasGroundGap (d.H + (h : ℂ) • totalNum N) (h / 8) := by sorry

end FermiLeeYang
