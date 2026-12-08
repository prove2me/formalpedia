-- Prove2me | Theorems.hex_dd.hex_7e.Thm_TCS500_Atlas_TCS6483
-- name    : TCS500.Atlas.TCS6483
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:11.840453+00:00
-- url     : https://prove2.me/theorems/dd7e7814-b81a-5679-b0ce-c7f34d02964c
-- title:
--   Superlinear randomized query lower bounds for submodular minimization (TCS-6483)
-- statement:
--   Let $R(n)$ be the minimum worst-case number of value-oracle queries needed by a randomized algorithm to find an exact minimizer of every real-valued submodular function on $n$ elements, with success probability at least $2/3$. Is $R(n)=\omega(n)$, meaning $R(n)/n\to\infty$ as $n\to\infty$?
--
--   The ground set is $[n]$, and a function $F:2^{[n]}\to\mathbb R$ is submodular if $F(A)+F(B)\geq F(A\cup B)+F(A\cap B)$ for all subsets $A,B$. No monotonicity, nonnegativity, symmetry or normalization is promised. A query specifies any subset $S$ and receives its exact real value $F(S)$. The algorithm may adapt later queries to all previous values and its own random choices. Its final answer is a subset $S_*$ satisfying $F(S_*)\leq F(S)$ for every $S\subseteq[n]$; any minimizer is acceptable, including the empty or full set. For every fixed valid oracle $F$, the probability of a correct output is at least $2/3$. In the definition of $R(n)$, a cost bound $q$ requires at most $q$ oracle calls on every input and every outcome of the random choices, not just in expectation. Arbitrary finite local computation and exact operations on the oracle answers are free. The algorithm has no direct access to a formula, table or circuit for $F$. We use classical randomized query complexity: for each dimension, random coins select a deterministic adaptive query procedure, independently of $F$; the maps and distributions must define measurable success events. An algorithm may depend on $n$, so lower bounds also apply to nonuniform choices. The value magnitudes and their bit encodings do not enter the query cost. Exhaustively querying all $2^n$ subsets shows that $R(n)$ is finite. A superlinear lower bound means that for each real constant $C>0$, all sufficiently large $n$ satisfy $R(n)>Cn$.
--
--   Give a complete Lean-checked superlinear lower bound in the specified randomized bounded-query model. Alternatively prove the negation of that growth statement: a fixed constant C and infinitely many dimensions admit correct algorithms using at most Cn queries. An O(n)-query algorithm for all dimensions would suffice for a negative answer but is stronger than the logical negation. A deterministic lower bound, a lower bound on parallel rounds, or hardness only for finding a nonempty proper minimizer does not establish the target.
-- source:
--   TCS-6483, Superlinear randomized query lower bounds for submodular minimization, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6483. Deeparnab Chakrabarty; Andrei Graur; Haotian Jiang; Aaron Sidford Improved Lower Bounds for Submodular Function Minimization, Theorems I.1–I.2 and “Limitations and Open Questions”, proceedings pages 248–249. https://doi.org/10.1109/FOCS54457.2022.00030. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Optimization.lean (Atlas500.B.tcs6483).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS6483 :
    Atlas500.B.tcs6483 := by sorry
