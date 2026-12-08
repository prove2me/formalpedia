-- Prove2me | Theorems.hex_e3.hex_97.Thm_TCS500_Atlas_TCS5332
-- name    : TCS500.Atlas.TCS5332
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:23.965297+00:00
-- url     : https://prove2.me/theorems/e39743dc-f3ae-57d5-b9ff-40d8b3850e1b
-- title:
--   Weak automatability of Resolution (TCS-5332)
-- statement:
--   Is there a deterministic algorithm, running in time polynomial in $|F|+s$, that on input a CNF formula $F$ and a unary proof budget $1^{s}$ distinguishes the following two promised cases: $F$ is satisfiable, or $F$ has a Resolution refutation with at most $s$ clauses?
--
--   A CNF formula is an explicit conjunction of clauses over finitely many Boolean variables. Each clause is a disjunction of literals, where a literal is a variable or its negation. Let $|F|$ be its ordinary binary encoding length, including literal indices and clause boundaries. Variables may be renamed consecutively in polynomial time.
--
--   A Resolution derivation is a finite sequence of clauses. Each line is an input clause of $F$, or follows from two earlier lines by
--
--
--   $$
--   \frac{A\lor x\qquad B\lor\neg x}{A\lor B},
--   $$
--
--
--   where neither $A$ nor $B$ contains the pivot variable $x$. Repeated literals are identified. A refutation ends in the empty clause, which is false under every assignment. Its length is the number of clauses in the sequence. Earlier lines may be reused: this is general directed-acyclic-graph Resolution, with no tree-like or regularity restriction.
--
--   The integer $s\geq1$ is encoded in unary, so the input length is proportional to $|F|+s$. The short refutation is promised to exist but is not given to the algorithm. Counting total proof symbols instead of clauses changes this polynomial-time question only by polynomial factors, since every clause uses variables of $F$.
--
--   One fixed uniform deterministic algorithm must halt within a fixed polynomial bound on every input. It must output SAT whenever $F$ is satisfiable, and UNSAT whenever $F$ has a refutation of length at most $s$. These cases are disjoint by soundness of Resolution. If $F$ is unsatisfiable but all its Resolution refutations have length greater than $s$, either output is allowed. Malformed encodings can be rejected immediately.
--
--   No satisfying assignment or refutation has to be output. In particular, the task does not ask whether a refutation of length at most $s$ exists on every input: an UNSAT output is allowed even when all Resolution refutations are longer. This promise distinction is the decision formulation of weak automatability, corresponding to allowing efficiently checkable proofs in another fixed proof system instead of insisting on Resolution output.
--
--   Construct the stated deterministic polynomial-time separator, or prove that no such separator exists. If a lower bound assumes a complexity separation, that separation must also be proved to settle the negative answer. Hardness of finding a Resolution refutation, estimating its minimum length, or solving unrestricted SAT does not establish hardness of this particular promise separator without a reduction that respects its two promised cases.
-- source:
--   TCS-5332, Weak automatability of Resolution, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-5332. Atserias, Albert Proof Complexity and Its Relations to SAT Solving (Invited Talk), Complete one-page abstract: the remaining question is distinguishing satisfiable formulas from formulas with short Resolution refutations. https://doi.org/10.4230/LIPIcs.STACS.2025.1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/ProofSystems.lean (Atlas500.GroupC.TCS5332).

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs

theorem TCS500.Atlas.TCS5332 :
    Atlas500.GroupC.TCS5332 := by sorry
