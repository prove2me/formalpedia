-- Prove2me | Theorems.hex_e2.hex_8c.Thm_OrderTrotter_lemma_3
-- name    : OrderTrotter.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:05.949558+00:00
-- url     : https://prove2.me/theorems/e28c97dd-cb9a-58f8-85bb-25680c787f51
-- title:
--   Lemma 3: $\tilde A_{p,c}$ is a linear combination of nested commutators of $p+1$ Hamiltonian terms
-- statement:
--   For the nearest-neighbour chain with Hermitian local terms, every even $p\ge2$, every $\pi\in S_n$ and every $\tau$, the leading-order error $\tilde A_{p,\pi}(\tau)$, i.e. the $\tau^{p+1}$ part of $e^{-iH\tau}-S^{(p)}_\pi(\tau)$, lies in the complex linear span of the nested commutators $[H_{j_1},[H_{j_2},\dots,[H_{j_p},H_{j_{p+1}}]]]$ with $j_1,\dots,j_{p+1}\in\{1,\dots,n\}$.
--
--   Differences from the source:
--   - generalization: translation-invariant H (H_j = I^{⊗(j−1)} ⊗ h ⊗ I^{⊗(n−j)}, Section II B / Definition 4) → arbitrary Hermitian 2-qubit local terms h_1, …, h_n; reason: the argument uses only locality; the paper says the bound applies to non-translation-invariant H (p. 10); taking h_j = h gives the source statement
--   - encoding: Ã_{p,c}, the leading-order contribution to A_{p,c} → leadErr = τ^{p+1} times the (p+1)-th Taylor coefficient at τ = 0 of e^{−iHτ} − S^(p)_π(τ), for every real τ; reason: the lower coefficients vanish because S^(p) has order p, so this is the leading-order part
--   - encoding: patterns c ∈ {0,1}^{n−1} labelling S_c (Definition 7) → permutations π ∈ S_n with c = c(π) (pattern π : ℕ → Bool, 1-based, false outside 1..n−1); reason: every c is c(π) for some π; avoids depending on the well-definedness of S_c
--   - encoding: operators on (ℂ²)^{⊗(n+1)} with the spectral norm ‖·‖ → continuous linear endomorphisms of EuclideanSpace ℂ (Fin (n+1) → Fin 2) with the operator norm; H_j = embedding of h_j on qubits j, j+1; H_j := 0 for labels outside 1..n; reason: the operator norm for the Euclidean norm is the spectral norm; same operators
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Lemma 3, p. 6

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator
import Definitions.hex_20.hex_bf.Def_OrderTrotter_Chain
import Definitions.hex_55.hex_3c.Def_OrderTrotter_ErrorBlock

set_option autoImplicit false

namespace OrderTrotter

/-- Lemma 3 (arXiv:2610.03672v1, p. 6). For the chain with Hermitian local terms, every even
`p ≥ 2`, every `π ∈ S_n` and every `τ`, the leading-order error `Ã_{p,π}(τ)` (the `τ^{p+1}` part
of `e^{−iHτ} − S^{(p)}_π(τ)`) is a complex linear combination of nested commutators
`[H_{j_1}, [H_{j_2}, …, [H_{j_p}, H_{j_{p+1}}]]]` of `p + 1` Hamiltonian terms. -/
theorem lemma_3 (n : ℕ) (h : ℕ → TwoQubit) (hh : IsHermitianChain n h) (p : ℕ) (hp : Even p)
    (hp2 : 2 ≤ p) (π : Equiv.Perm (Fin n)) (τ : ℝ) :
    leadErr n h p π τ ∈ Submodule.span ℂ
      {A : Op n | ∃ js : Fin (p + 1) → ℕ, (∀ i, 1 ≤ js i ∧ js i ≤ n) ∧
        A = nestedComm (fun i => term n h (js i))} := by sorry

end OrderTrotter
