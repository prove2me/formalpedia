-- Prove2me | Theorems.hex_e5.hex_da.Thm_SparseTCount_corollary_5_4
-- name    : SparseTCount.corollary_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:41.35029+00:00
-- url     : https://prove2.me/theorems/e5da0b1f-543e-54e7-8944-cb2c908c2e9a
-- title:
--   Corollary 5.4 — approximate sparse QROM needs $\Omega(\min\{s,\sqrt{sm}\})$ expected T gates
-- statement:
--   There is an absolute constant $c>0$ such that for all $n,m,s$ with $m\ge2$, $4\le s\le2^n$ and every $\varepsilon<1/128$ there is a data vector $d$ with $|\operatorname{supp}(d)|\le s$ such that every adaptive QROM implementation $\mathcal A$ of $d$ with error $\varepsilon$ on all addresses satisfies
--   $$T_{\mathcal H}(\mathcal A)\ \ge\ c\min\{s,\sqrt{sm}\}.$$
--
--   This matches Theorem 3.4.
--
--   Differences from the source:
--   - reading: 'the adaptive T-count lower bound for the task is Ω(f)' → ∃ c > 0 (absolute) such that for the stated parameters there is a hard data vector d with |supp d| ≤ s, and every adaptive implementation of d (any number a of ancillas, any measurements) has T_H ≥ c f; reason: worst-case lower bound over s-sparse tables (Table 1 caption: 'worst-case T-count bounds'); the proof exhibits one hard table per parameter choice
--   - encoding: ‖E_d|_H − Φ_d‖_⋄ ≤ ε with ‖M‖_⋄ = sup_{k≥1} sup_{X≠0} ‖(M ⊗ I_k)(X)‖₁/‖X‖₁ (pp. 9, 12–13) → for every k ≥ 1 and every X supported on ℂ^k ⊗ H: ‖(id_k ⊗ E)(X) − (id_k ⊗ Φ)(X)‖₁ ≤ ε ‖X‖₁, Φ(X) = V X V† with V the partial isometry |x⟩|0^m⟩|0^a⟩ ↦ |x⟩|d_x⟩|0^a⟩; reason: the universal form of 'sup ≤ ε'; on operators supported on H, O_d X O_d† = V X V† for every unitary extension O_d; the reference system is written first, which does not change trace norms
--   - encoding: T_H(A) = sup_{ρ ∈ D(H)} T_ρ(A) (p. 10) → expTOn A B = sSup of the expected T counts over density operators ρ with P_H ρ = ρ; reason: the set is nonempty and bounded above by the worst-case T count of the finite tree, so sSup is the supremum
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
--   - encoding: addresses x ∈ {0,1}^n, data d_x ∈ {0,1}^m, registers |x⟩|z⟩|0^a⟩ → Qubits n = Fin n → Bool; the basis state reg3 x z w = Fin.append (Fin.append x z) w on n + m + a wires; reason: notation only
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Corollary 5.4, p. 39

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-- Corollary 5.4 (arXiv:2607.28260v2, p. 39). There is an absolute constant `c > 0` such that for
`m ≥ 2`, `4 ≤ s ≤ 2^n` and `ε < 1/128` some `s`-sparse data vector `d` forces every adaptive sparse
QROM implementation of `d` with error `ε` to have expected T count, maximized over inputs in `H`, at
least `c min{s, √(sm)}`. -/
theorem corollary_5_4 :
    ∃ c : ℝ, 0 < c ∧
      ∀ n m s : ℕ, 2 ≤ m → 4 ≤ s → s ≤ 2 ^ n → ∀ ε : ℝ, ε < 1 / 128 →
        ∃ d : DataVec n m, (supp d).card ≤ s ∧
          ∀ (a : ℕ) (A : ACircuit (n + m + a)), IsAdaptiveQROM A d Set.univ ε →
            c * min (s : ℝ) (Real.sqrt (s * m)) ≤ expTOn A (qromInputs (m := m) (a := a) Set.univ) := by sorry

end SparseTCount
