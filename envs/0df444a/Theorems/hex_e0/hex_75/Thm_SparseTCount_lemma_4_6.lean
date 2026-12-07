-- Prove2me | Theorems.hex_e0.hex_75.Thm_SparseTCount_lemma_4_6
-- name    : SparseTCount.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:46.939507+00:00
-- url     : https://prove2.me/theorems/e075f174-dd58-501e-aa0b-7b526e859aab
-- title:
--   Lemma 4.6 — complex sparse block encoding with normalization $2\bar s$
-- statement:
--   There is an absolute constant $C$ such that for all $n$, $s\ge1$, $0<\varepsilon_{\mathrm{BE}}\le1/2$ and every complex row- and column-$s$-sparse matrix $A\in\mathbb C^{2^n\times2^n}$ with $|a_{ij}|\le1$ there is a $(2\bar s,a,\varepsilon_{\mathrm{BE}})$-block-encoding $U$ of $A$ with $a\le C(n+\log_2(s/\varepsilon_{\mathrm{BE}}))$, implemented exactly by a unitary Clifford+T circuit with clean workspace whose T count and total qubit count are both at most
--   $$C\Big(\sqrt{2^ns\,(n+\log_2(1/\varepsilon_{\mathrm{BE}}))}+\log_2(1/\varepsilon_{\mathrm{BE}})\Big).$$
--
--   This is the block encoding used by the applications of §4.2.1–4.2.3.
--
--   Differences from the source:
--   - encoding: an integer s with s̄ = 2^{⌈log s⌉} → s ≥ 1; reason: s̄ and log(s/ε) are undefined at s = 0; the case s = 0 is the zero matrix
--   - reading: 'T count and qubit count both bounded by O(…)' for the block encoding → a unitary U with the block-encoding property, realized exactly by a unitary Clifford+T circuit W on a + n + w wires with clean workspace (W|z⟩|0^w⟩ = (U|z⟩)|0^w⟩), tCount W and a + n + w both ≤ C(…); reason: Definition 4.3: workspace returned to zero, included in the total qubit count
--   - encoding: ‖A − α(⟨0^a| ⊗ I)U(|0^a⟩ ⊗ I)‖ ≤ ε → IsBlockEncoding U α ε A: U unitary on a + n qubits (ancillas first) and specNorm (A − α·block U) ≤ ε; reason: Definition 4.3 with the operator norm
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Lemma 4.6, p. 29

import Mathlib
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms

/-- Lemma 4.6 (arXiv:2607.28260v2, p. 29). There is an absolute constant `C` such that for every
`s ≥ 1`, every `0 < ε ≤ 1/2` and every complex row- and column-`s`-sparse `2^n × 2^n` matrix `A`
with `|a_ij| ≤ 1` there is a `(2 s̄, a, ε)`-block-encoding `U` of `A` with `a ≤ C (n + log₂(s/ε))`,
implemented exactly by a unitary Clifford+T circuit with clean workspace whose T count and total
qubit count are both at most `C (√(2^n s (n + log₂(1/ε))) + log₂(1/ε))`. -/
theorem lemma_4_6 :
    ∃ C : ℝ, ∀ n s : ℕ, 1 ≤ s → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ A : Matrix (Qubits n) (Qubits n) ℂ, IsRowColSparse A s → (∀ i j, ‖A i j‖ ≤ 1) →
        ∃ (a w : ℕ) (U : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ) (W : UCircuit (a + n + w)),
          IsBlockEncoding U (2 * sBar s) ε A ∧ RealizesU W U ∧
          (a : ℝ) ≤ C * (n + Real.logb 2 (s / ε)) ∧
          (tCount W : ℝ) ≤ C * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (1 / ε))) +
            Real.logb 2 (1 / ε)) ∧
          ((a + n + w : ℕ) : ℝ) ≤ C * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (1 / ε))) +
            Real.logb 2 (1 / ε)) := by sorry

end SparseTCount
