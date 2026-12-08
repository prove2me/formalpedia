-- Prove2me | Theorems.hex_de.hex_e6.Thm_SustainedComplexity_lemma_S1
-- name    : SustainedComplexity.lemma_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:00.694559+00:00
-- url     : https://prove2.me/theorems/dee6fc46-0930-574a-aa5a-0afc4a895c64
-- title:
--   Lemma S1 — the chain H_n = Z_1 + Σ_j [h_jQ_j + J_j(g_j + Q_j)Z_{j+1}] satisfies the k-th no-resonance condition for some parameters
-- statement:
--   For every number of qubits $n$ and every $k$, there are parameters $(h_1,g_1,J_1,\dots,h_{n-1},g_{n-1},J_{n-1})\in\mathbb R^{3(n-1)}$ such that $H_n=Z_1+\sum_{j=1}^{n-1}[h_jQ_j+J_j(g_j+Q_j)Z_{j+1}]$, $Q_j=X_j+Z_j$ (Eq. (22)), satisfies the $k$-th no-resonance condition.
--
--   Differences from the source:
--   - encoding: any number of qubits n, any k → n ≥ 1 and k > 0; reason: H_n contains Z_1, so n ≥ 1; Definition S3 defines the condition for integers k > 0
--   - encoding: (h_j, g_j, J_j) ∈ ℝ^{3(n−1)} → three real sequences, of which H_n reads the first n − 1 entries; reason: same parameter space
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S1, SM p. 6 (PDF 15)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_dd.hex_17.Def_SustainedComplexity_Chain
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S1** (a nearest-neighbour spin chain with the `k`-th no-resonance condition).
arXiv:2609.26885v2, Lemma S1, SM p. 6 (PDF 15).

For every number of qubits `n ≥ 1` and every `k > 0` there are parameters
`(h_1, g_1, J_1, …, h_{n−1}, g_{n−1}, J_{n−1}) ∈ ℝ^{3(n−1)}` such that
`H_n = Z_1 + ∑_{j=1}^{n−1} [h_j Q_j + J_j (g_j + Q_j) Z_{j+1}]`, `Q_j = X_j + Z_j` (Eq. (22)),
satisfies the `k`-th no-resonance condition. (`H_n` reads only the first `n − 1` terms of the
sequences `h`, `g`, `J`.) -/
theorem lemma_S1 (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 0 < k) :
    ∃ h g J : ℕ → ℝ, HasNoResonance k (chainHam n h g J) := by sorry

end SustainedComplexity
