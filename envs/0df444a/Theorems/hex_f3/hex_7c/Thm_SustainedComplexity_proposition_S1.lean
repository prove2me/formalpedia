-- Prove2me | Theorems.hex_f3.hex_7c.Thm_SustainedComplexity_proposition_S1
-- name    : SustainedComplexity.proposition_S1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:17.902912+00:00
-- url     : https://prove2.me/theorems/f37cf775-38db-56b6-9572-36bfed5159c9
-- title:
--   Proposition S1 — diamond-norm ε-net of 𝒢_G of size ≤ ((n+2G)²(1+512G/ε)^256)^G
-- statement:
--   For every integer $G>0$ and every $\varepsilon>0$, let $\mathcal G_G=\{\mathcal N_G\circ\cdots\circ\mathcal N_1:\mathcal N_i\in\mathcal G\}$ be the channels obtained by concatenating $G$ two-qubit channels on $m=n+2G$ qubits. There is an $\varepsilon$-covering net $\{S_1,\dots,S_s\}\subseteq\mathcal G_G$ with $s\le((n+2G)^2(1+512G/\varepsilon)^{256})^G$: for every $\mathcal N\in\mathcal G_G$ some $i$ has $\|\mathcal N-S_i\|_\diamond\le\varepsilon$.
--
--   Differences from the source:
--   - encoding: ‖N − S_i‖_⋄ ≤ ε (diamond norm) → ‖(N − S_i) ⊗ id)(X)‖₁ ≤ ε for every X with ‖X‖₁ ≤ 1 on system ⊗ reference of equal dimension (DiamondNormLE); reason: this is the definition of the diamond-norm bound; written without a supremum
--   - encoding: a net {S_1, …, S_s} ⊆ 𝒢_G → a family S : Fin s → 𝒢_G; reason: repetitions only increase s; the bound on s is unchanged
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Proposition S1, SM p. 3 (PDF 12)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_b5.hex_04.Def_SustainedComplexity_Circuits
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Proposition S1** (Lemma 18 of Ref. [1]). arXiv:2609.26885v2, Proposition S1, SM p. 3 (PDF 12).

For every integer `G > 0` and every `ε > 0`, the set `𝒢_G` of compositions
`N_G ∘ ⋯ ∘ N_1` of `G` two-qubit channels acting on `m = n + 2G` qubits has an `ε`-covering net
`{S_1, …, S_s} ⊆ 𝒢_G` in the diamond norm of size `s ≤ ((n + 2G)² (1 + 512G/ε)^{256})^G`:
for every `N ∈ 𝒢_G` there is `i` with `‖N − S_i‖_⋄ ≤ ε`. -/
theorem proposition_S1 (n G : ℕ) (hG : 0 < G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : ℕ) (Snet : Fin s → (Op (Fin (n + 2 * G)) → Op (Fin (n + 2 * G)))),
      (∀ i, Snet i ∈ circuitMaps (n + 2 * G) G) ∧
      (s : ℝ) ≤ (((n + 2 * G : ℕ) : ℝ) ^ 2 * (1 + 512 * (G : ℝ) / ε) ^ 256) ^ G ∧
      ∀ N ∈ circuitMaps (n + 2 * G) G, ∃ i, DiamondNormLE (fun X => N X - Snet i X) ε := by sorry

end SustainedComplexity
