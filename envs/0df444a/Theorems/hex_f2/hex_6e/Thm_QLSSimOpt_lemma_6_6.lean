-- Prove2me | Theorems.hex_f2.hex_6e.Thm_QLSSimOpt_lemma_6_6
-- name    : QLSSimOpt.lemma_6_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:23.253606+00:00
-- url     : https://prove2.me/theorems/f26ee2e8-d059-54e4-9a11-9d519b6eaedd
-- title:
--   Lemma 6.6 — unbounded-error parity: an algorithm computing z₁ ⊕ ⋯ ⊕ z_m with probability > 1/2 for every z has a run with ≥ m/2 bit queries
-- statement:
--   Let $\mathcal C$ be a quantum query algorithm with access to $z\in\{0,1\}^m$ through the bit oracle $|i\rangle|c\rangle\mapsto|i\rangle|c\oplus z_i\rangle$, whose output bit is its final classical flag. If for every $z$ the probability that $\mathcal C$ outputs $z_1\oplus\cdots\oplus z_m$ is strictly greater than $1/2$, then for some $z$ some run of $\mathcal C$ of positive probability on $z$ makes at least $m/2$ bit queries.
--
--   Differences from the source:
--   - reading: "quantum algorithm" with queries, extra one- and two-qubit gates and qubits (§2.3, p. 8; Section 6, p. 25) → `QueryAlg`: a finite tree of extra gates (any one- or two-qubit unitary), queries (U_A, U_b, their adjoints, each possibly controlled by one wire; one query each), single-wire computational-basis measurements selecting the subtree, and leaves with a classical flag and output wires; Q_A, Q_b = `queries` = the largest count in any run of positive probability on the given oracles; extra gates = `maxGates` (largest over all root-to-leaf paths); qubits = `N`; reason: the resource conventions of §2.3 and the run-wise query counts of Section 6; adaptive algorithms with intermediate measurements and heralded flags are all instances
--   - encoding: "some run of 𝒞 uses at least m/2 bit queries" → ∃ z, m/2 ≤ Q(𝒞, z), the largest number of bit queries in a run of positive probability on z; reason: the proof bounds the queries of every run by T (p. 30)
--   - encoding: bit oracle |i⟩|c⟩ ↦ |i⟩|c ⊕ z_i⟩ → ⌈log₂ m⌉ index qubits and one target qubit; identity on index strings i ≥ m; reason: unused index strings need some action
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Lemma 6.6, p. 29

import Mathlib
import Definitions.hex_33.hex_15.Def_QLSSimOpt_History

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Lemma 6.6 (unbounded-error parity lower bound), arXiv:2609.33686v1, p. 29. If a quantum algorithm
`𝒞` with bit-oracle access to `z ∈ {0,1}^m` outputs `z₁ ⊕ ⋯ ⊕ z_m` with probability strictly greater
than `1/2` for every `z`, then some run of `𝒞` (of positive probability, on some `z`) uses at least
`m/2` bit queries. -/
theorem lemma_6_6 (m : ℕ) (𝒞 : BitAlg m)
    (h : ∀ z : Fin m → Bool, 1 / 2 < 𝒞.flagProb (bitOrc m z) (parity z)) :
    ∃ z : Fin m → Bool, (m : ℝ) / 2 ≤ (𝒞.queries (bitOrc m z) () : ℝ) := by sorry

end QLSSimOpt
