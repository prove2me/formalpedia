-- Prove2me | Theorems.hex_e0.hex_b7.Thm_QTimeLock_lemma_2_7
-- name    : QTimeLock.lemma_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:07.514479+00:00
-- url     : https://prove2.me/theorems/e0b7fc95-3707-5678-80e2-3aa27cbe3213
-- title:
--   Lemma 2.7 — exact Grover search with $O(\sqrt N)$ queries
-- statement:
--   Suppose exactly one element $s\in[N]$ is marked, and an algorithm has oracle access to
--   $$R_s:=I-2|s\rangle\langle s|$$
--   on the space with orthonormal basis $\{|\bot\rangle,|1\rangle,\dots,|N\rangle\}$, so that $R_s|\bot\rangle=|\bot\rangle$. Then there is an algorithm that finds $s$ with probability $1$ using $O(\sqrt N)$ queries to $R_s$.
--
--   Precisely: there is an absolute constant $C$ such that for every $N\ge1$ some query algorithm, which does not depend on $s$ except through the oracle, makes at most $C\sqrt N$ queries and outputs $s$ with probability exactly $1$ for every $s\in[N]$.
--
--   This is the exact search of [BHMT02] on which the solver of Construction 3.1 is modelled.
--
--   Differences from the source:
--   - reading: O(√N) queries → ∃ absolute constant C, ∀ N ≥ 1, at most C√N queries; reason: standard meaning of O(·) with the constant fixed before N
--   - reading: an algorithm with oracle access to R_s → a query algorithm: fixed initial unit vector on the search space ⊗ a finite workspace, Q queries R_s ⊗ I each followed by a fixed unitary, final POVM with outcomes in [N]; reason: the standard quantum query model; the algorithm of the proof uses no workspace and a computational-basis measurement, an instance of this model
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, p. 10, Lemma 2.7

import Mathlib
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QTimeLock

/-- **Lemma 2.7** ([BHMT02]; arXiv:2609.38894v1, p. 10). Suppose exactly one element `s ∈ [N]` is
marked. Given oracle access to `R_s := I − 2|s⟩⟨s|` on the space with orthonormal basis
`{|⊥⟩, |1⟩, …, |N⟩}` (so `R_s|⊥⟩ = |⊥⟩`), there is an algorithm that finds `s` with probability `1`
using `O(√N)` queries to `R_s`: one absolute constant `C` such that for every `N ≥ 1` some algorithm,
independent of `s`, makes at most `C√N` queries and outputs `s` with probability `1` for every `s`. -/
theorem lemma_2_7 :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∃ Q : ℕ, (Q : ℝ) ≤ C * Real.sqrt N ∧
      ∃ A : SearchAlg N Q, ∀ s : Fin N, A.succProb s = 1 := by sorry

end QTimeLock
