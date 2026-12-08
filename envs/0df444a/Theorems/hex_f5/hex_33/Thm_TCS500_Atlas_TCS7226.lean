-- Prove2me | Theorems.hex_f5.hex_33.Thm_TCS500_Atlas_TCS7226
-- name    : TCS500.Atlas.TCS7226
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:43.830151+00:00
-- url     : https://prove2.me/theorems/f533b9a2-6d15-53c6-ac22-f5c3e67db959
-- title:
--   Woodall’s conjecture (TCS-7226)
-- statement:
--   For every finite weakly connected loopless directed multigraph $D$ that is not strongly connected, let $\tau(D)$ be the minimum size of a directed cut. Do there exist $\tau(D)$ pairwise arc-disjoint dijoins in $D$? All arcs have unit capacity, and a dijoin must meet every directed cut. Equivalently, can the arcs be colored with $\tau(D)$ colors so that every directed cut contains every color?
--
--   A directed multigraph is a finite vertex set $V$, a finite set $A$ of individually distinguished arcs, and two maps $\operatorname{tail},\operatorname{head}:A\to V$. For every arc its tail differs from its head. Parallel arcs and arcs in both directions between the same vertices are allowed. Weak connectivity means that every two vertices are connected after forgetting arc directions. Strong connectivity means that every ordered pair of vertices is joined by a directed path, including a path of length zero from a vertex to itself. The graph is assumed weakly connected and not strongly connected, so in particular it has at least two vertices.
--
--   For $\varnothing\ne U\subsetneq V$, define
--
--
--   $$
--
--   \delta^+(U)=\{a\in A:\operatorname{tail}(a)\in U,\ \operatorname{head}(a)\notin U\},
--   \qquad
--   \delta^-(U)=\{a\in A:\operatorname{tail}(a)\notin U,\ \operatorname{head}(a)\in U\}.
--
--   $$
--
--
--   A directed cut, also called a dicut, is $\delta^+(U)$ for such a set $U$ with $\delta^-(U)=\varnothing$. The hypotheses ensure that the family of dicuts is nonempty and none of its members is empty. Thus
--
--
--   $$
--
--   \tau(D)=\min\{|\delta^+(U)|:\varnothing\ne U\subsetneq V,\ \delta^-(U)=\varnothing\}
--
--   $$
--
--
--   is a well-defined positive integer. Parallel arcs are counted separately.
--
--   A dijoin is a subset $J\subseteq A$ such that $J\cap B\ne\varnothing$ for every dicut $B$. A family $J_1,\ldots,J_{\tau(D)}$ is pairwise arc-disjoint when $J_i\cap J_j=\varnothing$ for all $i\ne j$. It need not cover all arcs. No arc has a weight, capacity zero or capacity greater than one. This is an existence assertion, without an algorithm, running-time bound, randomness, approximation or restricted graph class.
--
--   Give a complete mathematically correct Lean proof that every graph in the stated domain has $\tau(D)$ pairwise arc-disjoint dijoins, or exhibit a finite graph in that domain and give a complete Lean proof that no such family exists. The target is the universal min–max assertion; it is not a numerical approximation to a packing value. A constant-fraction guarantee, a fractional packing, a theorem for a proper subclass or a counterexample requiring zero-capacity arcs does not settle it.
-- source:
--   TCS-7226, Woodall’s conjecture, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7226. Alexander Schrijver Combinatorial Optimization: Polyhedra and Efficiency, Survey of Problems, Questions, and Conjectures, Questions 33–34, printed page 1457; Question 34 refers to page 962. Author-posted survey: https://homepages.cwi.nl/~lex/files/spqc.ps https://homepages.cwi.nl/~lex/co/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Combinatorics.lean (Atlas500.B.tcs7226).

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

theorem TCS500.Atlas.TCS7226 :
    Atlas500.B.tcs7226 := by sorry
