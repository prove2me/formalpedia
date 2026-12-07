-- Prove2me | Theorems.hex_f7.hex_51.Thm_SparseTCount_lemma_4_10
-- name    : SparseTCount.lemma_4_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:12.68097+00:00
-- url     : https://prove2.me/theorems/f751ecd8-2644-57ab-ae45-95d6c3ffb701
-- title:
--   Lemma 4.10 — QSVT of a sparse matrix with $O(d(\sqrt{2^ns(n+\log(sd/\varepsilon))}+\log(sd/\varepsilon)))$ T gates (corrected: ancilla bound $O(1+n+\log(sd/\varepsilon))$)
-- statement:
--   There is an absolute constant $C$ such that the following holds for all $n$, $s\ge1$, $d\ge1$ and $0<\varepsilon<1$. Let $A\in\mathbb C^{2^n\times2^n}$ be row- and column-$s$-sparse with $\|A\|\le1$, and let $P\in\mathbb R[x]$ have degree $d$, $|P(x)|\le1$ on $[-1,1]$ and $P(-x)=(-1)^dP(x)$. Let $\alpha=2\bar s$ be the normalization of the complex sparse block encoding (Lemma 4.6). Then there is a $(1,a,\varepsilon)$-block-encoding of $P^{(SV)}(A/\alpha)$ with $a\le C(1+n+\log_2(sd/\varepsilon))$, realized exactly by a unitary Clifford+T circuit with clean workspace using at most
--   $$C\,d\,\Big(\sqrt{2^ns\,(n+\log_2(sd/\varepsilon))}+\log_2(sd/\varepsilon)\Big)$$
--   $T$ gates.
--
--   Differences from the source:
--   - reading: 'Let α be the normalization factor in the complex sparse block encoding of A, so α = Θ(s)' → α = 2 s̄ = 2·2^{⌈log₂ s⌉}; reason: the complex sparse block encoding is Lemma 4.6, whose normalization is exactly 2 s̄
--   - reading: no range for ε and d → 0 < ε < 1, d ≥ 1, s ≥ 1; reason: log(sd/ε) must be defined and positive; at d = 0 the bound is 0 T gates, false for constant P = c with c ∉ {0, ±1}
--   - correction: '(1, O(n + log(sd/ε)), ε)-block-encoding' → a ≤ C(1 + n + log₂(sd/ε)) ancillas; reason: boundary convention: at n = 0, s = d = 1 and ε close to 1 the printed O(n + log(sd/ε)) is below 1 and forces a = 0, but a 1×1 unitary has a block of modulus 1, so A = 0, P(x) = x (P^{(SV)}(A/α) = 0) has no such block encoding for ε < 1; for n ≥ 1 the two bounds agree up to the factor 2 (n ≥ 1 and log₂(sd/ε) > 0), so only the degenerate corner changes
--   - encoding: P^{(SV)} via a singular value decomposition → R(A†A) for even d, A R(A†A) for odd d (P(x) = R(x²), resp. x R(x²)); reason: equal to the paper's sums for every decomposition
--   - encoding: ‖A − α(⟨0^a| ⊗ I)U(|0^a⟩ ⊗ I)‖ ≤ ε → IsBlockEncoding U α ε A: U unitary on a + n qubits (ancillas first) and specNorm (A − α·block U) ≤ ε; reason: Definition 4.3 with the operator norm
--   - reading: O(·), Ω(·), Θ(·) and log → absolute constants quantified before every parameter; log is log₂ (Real.logb 2); reason: the paper's O/Ω are uniform absolute constants and its logarithms are base 2 (s̄ = 2^{⌈log s⌉}, log₂|C|)
--   - encoding: Clifford+T circuits: Clifford gates, T gates and clean ancillas in |0⟩ (Definition 2.1, p. 10) → circuits over the gate set {H, S, CNOT, T} (the published CliffordTS); unitary circuits are gate lists, adaptive circuits finite measurement trees (the published AdaptiveCircuit); reason: H, S, CNOT generate every Clifford unitary up to a global phase, which neither a channel nor a T count sees; T† = T S³ costs one T gate; measurement trees of finite depth are the paper's model (p. 10)
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Lemma 4.10, p. 31

import Mathlib
import Definitions.hex_c5.hex_10.Def_SparseTCount_BlockEncoding

namespace SparseTCount

open QAlgorithms Polynomial

/-- Lemma 4.10 (arXiv:2607.28260v2, p. 31). There is an absolute constant `C` such that for every
`s ≥ 1`, `d ≥ 1`, `0 < ε < 1`, every complex row- and column-`s`-sparse `2^n × 2^n` matrix `A` with
`‖A‖ ≤ 1` and every real polynomial `P` of degree `d` with `|P(x)| ≤ 1` on `[-1, 1]` and
`P(-x) = (-1)^d P(x)`, there is a `(1, a, ε)`-block-encoding of `P^{(SV)}(A/α)`, `α = 2 s̄` the
normalization of the complex sparse block encoding (Lemma 4.6), with `a ≤ C (1 + n + log₂(sd/ε))` (corrected: the additive `1`, a boundary convention; at
`n = 0`, `s = d = 1` and `ε → 1` the printed `O(n + log(sd/ε))` forces `a = 0`, impossible),
realized exactly by a unitary Clifford+T circuit with clean workspace and T count at most
`C d (√(2^n s (n + log₂(sd/ε))) + log₂(sd/ε))`. -/
theorem lemma_4_10 :
    ∃ C : ℝ, ∀ n s d : ℕ, 1 ≤ s → 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ A : Matrix (Qubits n) (Qubits n) ℂ, IsRowColSparse A s → specNorm A ≤ 1 →
        ∀ P : ℝ[X], P.natDegree = d → (∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) →
          (∀ x : ℝ, P.eval (-x) = (-1) ^ d * P.eval x) →
          ∃ (a w : ℕ) (U : Matrix (Qubits (a + n)) (Qubits (a + n)) ℂ) (W : UCircuit (a + n + w)),
            IsBlockEncoding U 1 ε (svt P (((2 * sBar s : ℕ) : ℂ)⁻¹ • A)) ∧ RealizesU W U ∧
            (a : ℝ) ≤ C * (1 + n + Real.logb 2 (s * d / ε)) ∧
            (tCount W : ℝ) ≤ C * d * (Real.sqrt ((2 : ℝ) ^ n * s * (n + Real.logb 2 (s * d / ε))) +
              Real.logb 2 (s * d / ε)) := by sorry

end SparseTCount
