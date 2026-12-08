-- Prove2me | Theorems.hex_fe.hex_43.Thm_QMA2QuantumSep_theorem_5_1
-- name    : QMA2QuantumSep.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:12.917702+00:00
-- url     : https://prove2.me/theorems/fe43cf19-9f38-5856-a7fb-c9fe7e80a9b1
-- title:
--   Theorem 5.1: there is a unitary oracle $U$ with $\mathsf{QMA}^U\neq\mathsf{QMA}(2)^U$
-- statement:
--   There is a unitary oracle $U=(U(n))_{n\ge1}$, $U(n)$ a unitary on $2n+1$ qubits, such that $\mathsf{QMA}^U\neq\mathsf{QMA}(2)^U$. Here $\mathsf{QMA}^U$ and $\mathsf{QMA}(2)^U$ are the classes of languages over $\{0,1\}$ decided by polynomial-time uniform families of oracle quantum circuits (a fixed finite universal gate set plus $U(r)$ gates) with completeness $2/3$ and soundness $1/3$, with one polynomial-length witness, resp. two unentangled polynomial-length witnesses.
--
--   Differences from the source:
--   - reading: 'a unitary oracle U' (format not fixed on p. 13) → U = (U(n))_{n≥1}, U(n) a unitary on 2n+1 qubits; U(0) exists in the type but cannot be queried; reason: the format of the proof in Appendix A (p. 23)
--   - reading: 'standard definitions of QMA and QMA(2); see, e.g., Watrous [Wat09]' relative to U → uniform families over the gate set {H, S, T, X, CNOT} plus U(r) and U(r)† gates (r ≥ 1) on any 2r+1 distinct wires; a classical polynomial-time generator outputs the witness length(s), ancilla count, output wire and gate list from 1^n; thresholds 2/3 and 1/3; reason: Watrous's definition with a fixed finite universal gate set; inverse queries are standard quantum-oracle access, and U_P is self-inverse in the proof
--   - encoding: witness states (QMA(2): two unentangled witnesses) → normalized pure states ψ (QMA) and ψ₁ ⊗ ψ₂ of possibly different polynomial lengths (QMA(2)); reason: acceptance is convex in the witness, so pure and mixed witnesses give the same class; unequal lengths pad to equal ones
-- source:
--   Bostanci et al., arXiv:2609.02865v1, Theorem 5.1, p. 13

import Mathlib
import Definitions.hex_96.hex_d3.Def_QMA2QuantumSep_Relativized

set_option autoImplicit false

namespace QMA2QuantumSep

/-- Theorem 5.1 (arXiv:2609.02865v1, p. 13; restated with its proof in Appendix A, p. 23). There
exists a unitary oracle `U` such that `QMA^U ≠ QMA(2)^U`.

`U = (U(n))_{n ≥ 1}` with `U(n)` a unitary on `2n + 1` qubits (the format of Appendix A);
`QMA^U` and `QMA(2)^U` are the standard classes of languages decided by polynomial-time uniform
oracle verifiers (fixed finite gate set plus `U(r)` gates) with completeness `2/3` and soundness `1/3`,
with one witness, resp. two unentangled witnesses. -/
theorem theorem_5_1 : ∃ U : UOracle, QMAClass U ≠ QMA2Class U := by sorry

end QMA2QuantumSep
