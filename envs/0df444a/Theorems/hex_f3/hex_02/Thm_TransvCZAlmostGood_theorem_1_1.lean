-- Prove2me | Theorems.hex_f3.hex_02.Thm_TransvCZAlmostGood_theorem_1_1
-- name    : TransvCZAlmostGood.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:38.137352+00:00
-- url     : https://prove2.me/theorems/f302e8d7-2f97-5c3b-b442-1c5dc2f92ccf
-- title:
--   Theorem 1.1 — almost-good qLDPC codes and qLTCs with nontrivial transversal logical $C^{r-1}Z$ gates
-- statement:
--   For every integer $r\ge2$ there exist
--   1. $[[N,\Theta(N),\Theta(N/(\log N)^{r-1})]]$ quantum LDPC codes, and
--   2. $[[N,\Theta(N),\Theta(N/(\log N)^{2r-1})]]$ quantum locally testable codes with soundness $\Theta(1/(\log N)^{2r-1})$,
--
--   that support nontrivial transversal logical $C^{r-1}Z$ gates. Each item means an infinite family of $r$-tuples of qubit CSS codes with parity checks of bounded row and column weight, $N$ total physical qubits ($N\to\infty$), every block of at least $cN$ qubits, $\Theta(N)$ logical qubits in total, every block of distance (and, in item 2, soundness) of the stated order, and a set of $C^{r-1}Z$ gates, each acting on one qubit of each block with every qubit used at most once, whose product preserves the joint code space and does not act on it as a scalar. The constants depend only on $r$.
--
--   This combines near-optimal code parameters, the LDPC property (resp. local testability) and transversal non-Clifford gates.
--
--   Differences from the source:
--   - reading: [[N, Θ(N), Θ(f(N))]] codes supporting a gate on r code blocks → N = total qubits of the r blocks, each block ≥ cN qubits; K = total logical qubits with cN ≤ K ≤ CN; every block has distance (and for qLTCs soundness) between c·f and C·f; LDPC weights ≤ w for every block; reason: the proof gives one block with Θ(N) logical qubits and the others with Ω(1) and states "the rate of the combined blocks is still constant" ((5.70)–(5.71), p. 41)
--   - encoding: codes over F_q (q = 2^s), parameters over F_2 by restriction of scalars; log N → binary CSS codes (parity-check matrices over ZMod 2); natural logarithm; reason: the qubits are the F_2-coordinates (Definition 2.13); Θ is insensitive to the base of the logarithm
--   - reading: supports a nontrivial transversal logical C^{r-1}Z gate → a set of C^{r-1}Z gates, one qubit per block per gate, each qubit in at most one gate, preserving the joint code space and not acting on it as a scalar; reason: the standard meaning; (2.23) and Lemma 5.6 (p. 7, 42)
--   - encoding: Θ(·) along a code family → ∃ c, C > 0 (depending only on r) before the family, ∃ uniform weight bound w, a sequence of codes with strictly increasing N; reason: two-sided Θ as printed; "family" = infinitely many N
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Theorem 1.1, p. 2

import Mathlib
import Definitions.hex_3b.hex_ca.Def_TransvCZAlmostGood_CSSCode

namespace TransvCZAlmostGood

/-- Theorem 1.1: for every integer `r ≥ 2` there exist `[[N, Θ(N), Θ(N/(log N)^{r-1})]]` quantum LDPC
codes and `[[N, Θ(N), Θ(N/(log N)^{2r-1})]]` quantum locally testable codes with soundness
`Θ(1/(log N)^{2r-1})` that support nontrivial transversal logical `C^{r-1}Z` gates. -/
theorem theorem_1_1 (r : ℕ) (hr : 2 ≤ r) :
    QLDPCFamilyWithGate r (r - 1) ∧ QLTCFamilyWithGate r (2 * r - 1) := by sorry

end TransvCZAlmostGood
