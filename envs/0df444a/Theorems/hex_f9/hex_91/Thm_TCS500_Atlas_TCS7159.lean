-- Prove2me | Theorems.hex_f9.hex_91.Thm_TCS500_Atlas_TCS7159
-- name    : TCS500.Atlas.TCS7159
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:35.181699+00:00
-- url     : https://prove2.me/theorems/f9919a70-4347-5db1-a54a-488081020283
-- title:
--   Hartmanis–Stearns conjecture (TCS-7159)
-- statement:
--   For every integer $b\ge 2$ and every real $x\in[0,1)$, if a deterministic multitape Turing machine generates the base-b digits of x in order with a constant bound on the time between successive digits, must x be rational or transcendental?
--
--   Write $x=\sum _{n\ge 1}d_{n} b^{- n}$, where $d_{n}\in \{0,\ldots ,b- 1\}$, using the unique expansion that is not eventually all $b-1$. A terminating expansion continues with zeros. Rational means $x=p/q$ for integers p,q with $q\ne 0$. Algebraic means $P(x)=0$ for a nonzero polynomial P with integer coefficients; transcendental means not algebraic. A machine has a finite control, a fixed finite tape alphabet, and a fixed finite number of two-way infinite work tapes, each with one head and initially blank. Each transition reads the symbols under the heads, writes at those cells, changes state and moves each head at most one cell. It may also append one digit to a separate write-only output stream; written digits are irrevocable. It starts with no input and no advice or oracle and runs indefinitely. There must be a constant $C\ge 1$ such that its first digit appears by step C and, writing $t_{n}$ for the step at which $d_{n}$ appears, $1\le t_{n+1}- t_{n}\le C$ for every $n\ge 1$. The finite machine and C may depend on the fixed x and b, but not on n. This is the constant-delay, or real-time, convention used by this card. Restricting to [0,1) only removes an integer part, which does not change rationality or transcendence.
--
--   Prove the implication for all bases, numbers and machines just defined, or refute it by exhibiting an algebraic irrational x, a base b and a machine with proofs of correct infinite digit generation and a uniform constant delay. A computation of any finite prefix, a slower digit algorithm or a theorem restricted to finite automata does not settle the statement.
-- source:
--   TCS-7159, Hartmanis–Stearns conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7159. Boris Adamczewski; Julien Cassaigne; Marion Le Gonidec On the computational complexity of algebraic numbers: the Hartmanis–Stearns problem revisited, Published 2020; arXiv revision 2, 14 November 2017 read: Introduction, Problem HS, Remark 1.1, Theorems 1.2–1.3 and §5.2. The pushdown result uses a digit-index transducer, not an unrestricted constant-delay multitape enumerator. https://arxiv.org/abs/1601.02771. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Streams.lean (Atlas500.GroupC.TCS7159).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS7159 :
    Atlas500.GroupC.TCS7159 := by sorry
