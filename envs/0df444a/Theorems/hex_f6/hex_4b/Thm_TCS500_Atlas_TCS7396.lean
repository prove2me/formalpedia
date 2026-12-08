-- Prove2me | Theorems.hex_f6.hex_4b.Thm_TCS500_Atlas_TCS7396
-- name    : TCS500.Atlas.TCS7396
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:42.709489+00:00
-- url     : https://prove2.me/theorems/f64b4b17-77a7-51cf-90fc-37629af8f9c0
-- title:
--   Linear-query lower bound for sparse binary matrix rank estimation (TCS-7396)
-- statement:
--   Do there exist a fixed integer $d\ge2$, a fixed rational $\varepsilon\in(0,1/2)$, constants $c>0$ and $n_0\ge1$, such that
--
--   $$
--   Q_d(n,\varepsilon)\ge cn\qquad\text{for every integer }n\ge n_0?
--   $$
--
--    Here $Q_d(n,\varepsilon)$ is the minimum randomized adaptive row/column-query cost, defined below, for estimating the rank over $\mathbb F_2$ of every $n$-by-$n$ matrix having at most $d$ ones per row and column, to additive error $\varepsilon n$ with success probability at least $2/3$.
--
--   The field $\mathbb F_2=\{0,1\}$ uses arithmetic modulo two. Rank is the dimension of the span of the columns over that field, and belongs to $\{0,\ldots,n\}$. Both row and column degree bounds are promises; there are no symmetry or graph-incidence promises. The all-zero matrix and zero rows or columns are allowed.
--
--   A row query gives a label $i\in[n]$ and receives the complete list of indices j for which $A_{ij}=1$, in increasing order. A column query analogously returns every i with $A_{ij}=1$. Each list query costs one, and contains at most d indices. Query choices may depend on all previous answers and random coins. There is no free access to matrix-vector products or uniformly random nonzero entries. Random row or column labels can be chosen internally, but their lists still cost queries.
--
--   Define $Q_d(n,\varepsilon)$ as the minimum worst-case number of queries of a randomized decision tree returning a real estimate r with $\Pr[|r-\operatorname{rank}_{\mathbb F_2}(A)|\le\varepsilon n]\ge2/3$ on each eligible matrix. Arbitrary computation on the transcript is free. Query complexity is at most n by reading every row. The asymptotic limit is n tending to infinity with d and accuracy fixed; matching constants may depend on both. This is not an algorithm whose total time must be sublinear.
--
--   The original problem list includes rectangular matrices over finite fields; the imported card selected square matrices over $\mathbb F_2$. For binary matrices, the neighbor lists determine all nonzero values, so the interface is complete. Its conjectured general linear lower bound should mean a fixed nontrivial degree and accuracy regime, not a claim for every d: the d=1 class, for example, has much simpler rank structure.
--
--   Prove in Lean a linear row/column-query lower bound at every sufficiently large dimension for one fixed degree bound and precision. A refutation must negate this order of quantifiers using the same adaptive access and per-input success requirements.
-- source:
--   TCS-7396, Linear-query lower bound for sparse binary matrix rank estimation, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7396. Yuichi Yoshida Problem 68: Approximating Rank in the Bounded-Degree Model, Bertinoro 2014 problem entry, model and conjecture; indexed full entry retrieved after direct access returned 403. https://sublinear.info/index.php?title=Open_Problems%3A68. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Probes.lean (TCS500.Full.D.rankQueries).

import Definitions.hex_56.hex_7b.Def_TCS500_D_Graphs

theorem TCS500.Atlas.TCS7396 :
    TCS500.Full.D.rankQueries := by sorry
