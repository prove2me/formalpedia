-- Prove2me | Theorems.hex_f6.hex_42.Thm_FermiLeeYang_spin_encoding
-- name    : FermiLeeYang.spin_encoding
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:02.012536+00:00
-- url     : https://prove2.me/theorems/f64266ba-bce1-570d-a0cc-605037f5c428
-- title:
--   Section 1.3, Eqs. (15)–(18) — spin Lee-Yang Hamiltonians encode into the fermionic class, and the spin Lee-Yang theorem is recovered
-- statement:
--   Let $H_s=\sum_{i<j}(-w^z_{ij}Z_iZ_j+w^x_{ij}X_iX_j+w^y_{ij}Y_iY_j+w^{xy}_{ij}X_iY_j+w^{yx}_{ij}Y_iX_j)$ be an $n$-qubit Hamiltonian with real coefficients satisfying $w^z_{ij}\ge\|w_{ij}\|_{\rm op}$ for all $i<j$ (Eqs. (15)–(16)). (encoding) With two fermion modes per qubit (any Jordan–Wigner ordering) and the encoded Paulis (17), there are finitely many couplings $U_k\ge0$, $r_k,s_k\in\mathcal Q$ and a real $c_0$ such that $V=-\sum_kU_k(r_ks_k+s_k^\dagger r_k^\dagger)$ satisfies $P_{\rm enc}VP_{\rm enc}=P_{\rm enc}H_s^{\rm (17)}P_{\rm enc}+c_0P_{\rm enc}$, where $H_s^{(17)}$ is $H_s$ with the Paulis (17). (spin Lee-Yang theorem) For every $\beta>0$, every complex zero $h$ of $\mathrm{Tr}\exp(-\beta(H_s+h\sum_iZ_i))$ on $n$ qubits has $\mathrm{Re}\,h=0$.
--
--   Differences from the source:
--   - reading: 'every such H_s can be encoded … whose restriction to the encoded subspace is H_s up to an additive constant' → P_enc V P_enc = P_enc H_s^{(17)} P_enc + c₀ P_enc with V of the form (2c), U_k ≥ 0; reason: restriction to the encoded subspace is compression (as in Table 1); the constant is the printed 'up to an additive constant'
--   - reading: 'we can recover the spin Lee-Yang theorem' for H_s + hΣ_i Z_i → zero statement on the n-qubit space with the standard Paulis (Z|0⟩ = |0⟩); reason: the claim does not depend on the basis labelling: flipping every qubit maps the class (15)–(16) to itself (w^{xy}, w^{yx} change sign, ‖w‖op is unchanged) and h to −h
--   - encoding: ‖w_ij‖op with its explicit formula (p. 6) → the operator norm of w_ij on Euclidean ℝ²; reason: the paper's formula is this norm
--   - encoding: inverse temperature β, never stated → β : ℝ with 0 < β, every such β; reason: the paper uses β only as an inverse temperature with ϵ = β/M > 0 (p. 9); every positive β is covered
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.3, quantum spin Lee-Yang Hamiltonians as fermionic Lee-Yang Hamiltonians (Eqs. (15)–(18)), p. 6

import Definitions.hex_c6.hex_99.Def_FermiLeeYang_SpinEncoding
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.3, quantum spin Lee-Yang Hamiltonians as fermionic Lee-Yang Hamiltonians**
(Eqs. (15)–(18)). For every `n`-qubit Hamiltonian `H_s` of the class (15)–(16): (encoding) with two
fermion modes per qubit (any Jordan–Wigner ordering `e`) and the encoded Paulis (17), there is an
interaction `V` of the form (2c) with nonnegative couplings whose compression to the encoded subspace
is `H_s` up to an additive constant; (recovered spin Lee-Yang theorem) for every `β > 0` every zero
`h` of `Tr exp(−β(H_s + h Σ_i Z_i))` is purely imaginary (arXiv:2609.23942v2, Section 1.3,
Eqs. (15)–(18), p. 6). -/
theorem spin_encoding {n N : ℕ} (e : Fin n × Fin 2 ≃ Fin N) (c : SpinCoeffs n)
    (hc : c.IsLeeYang) :
    (∃ (K : ℕ) (U : Fin K → ℝ) (r s : Fin K → QOp N) (c₀ : ℝ), (∀ k, 0 ≤ U k) ∧
      encProj e * Vint U r s * encProj e =
        encProj e * spinHam c (encZ e) (encX e) (encY e) * encProj e + (c₀ : ℂ) • encProj e) ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (spinHamQubit c) (qubitZField n) h = 0 → h.re = 0) := by sorry

end FermiLeeYang
