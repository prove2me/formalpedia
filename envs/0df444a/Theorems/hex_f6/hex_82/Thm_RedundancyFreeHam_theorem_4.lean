-- Prove2me | Theorems.hex_f6.hex_82.Thm_RedundancyFreeHam_theorem_4
-- name    : RedundancyFreeHam.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:05.777487+00:00
-- url     : https://prove2.me/theorems/f682e129-26ac-566e-8579-9bf73a208538
-- title:
--   Theorem 4: the local Hamiltonian problem is QMA-complete for redundancy-free Pauli Hamiltonians
-- statement:
--   The local Hamiltonian problem is QMA-complete for redundancy-free Pauli Hamiltonians with terms of locality at most five, coefficients of magnitude at most one, and anticommutation-degree at most 26. That is, for instances $(n,(c_j,P_j)_j,a,b)$ satisfying these restrictions and the promise gap $b-a\ge(n+1)^{-c}$, deciding
--
--   $$\lambda_{\min}\Bigl(\sum_jc_jP_j\Bigr)\le a\qquad\text{versus}\qquad\lambda_{\min}\Bigl(\sum_jc_jP_j\Bigr)\ge b$$
--
--   is in QMA for every exponent $c$, and is QMA-hard under polynomial-time many-one reductions for some exponent $c$. Anticommutation alone thus suffices to reproduce the hardness of general quantum ground-state problems.
--
--   Differences from the source:
--   - reading: the local Hamiltonian problem for redundancy-free Pauli Hamiltonians with the stated restrictions → a promise problem: redundancy-freeness, locality ≤ 5, |c_j| ≤ 1, anticommutation-degree ≤ 26 and the gap b − a ≥ (n+1)^{−c} are part of the promise; membership for every c, hardness for some c; reason: the standard inverse-polynomial-gap formulation (p. 29: 'inverse-polynomial promise gap')
--   - encoding: QMA and QMA-hardness → the published InQMA and QMAHard of ContinuumCoulombHardness (uniform {H, T, CNOT} verifiers, 2/3 vs 1/3, polynomial-time many-one reductions), n written in unary; reason: the standard notions on bit strings
-- source:
--   arXiv:2610.03697v1, Theorem 4, p. 26 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Theorem 4, p. 26; Section VIII, pp. 26-30)

import Mathlib
import Definitions.hex_fb.hex_aa.Def_RedundancyFreeHam_LocalHam

open OAI.ContinuumCoulomb

namespace RedundancyFreeHam

/-- **Theorem 4** (arXiv:2610.03697v1, p. 26). The local Hamiltonian problem is QMA-complete for
redundancy-free Pauli Hamiltonians with terms of locality at most five, coefficients of magnitude
at most one, and anticommutation-degree at most 26: for every inverse-polynomial promise gap
`(n+1)^{−c}` the problem is in QMA, and for some `c` it is QMA-hard under polynomial-time many-one
reductions. -/
theorem theorem_4 :
    (∀ c : ℕ, InQMA (encodedProblem lhCodec (lhProblem c))) ∧
      ∃ c : ℕ, QMAHard lhCodec.encode (lhProblem c) := by sorry

end RedundancyFreeHam
