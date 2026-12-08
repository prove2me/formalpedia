-- Prove2me | Theorems.hex_f5.hex_b1.Thm_TCS500_Atlas_TCS7266
-- name    : TCS500.Atlas.TCS7266
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:00.737259+00:00
-- url     : https://prove2.me/theorems/f5b1226b-cfea-5589-9dad-e42a60594b9e
-- title:
--   Constant-factor approximation for uniform Sparsest Cut (TCS-7266)
-- statement:
--   Do there exist real constants $C\ge1$ and $K>0$, an integer constant $d\ge1$, and one uniform classical randomized Turing machine $A$ with the following property? For every finite simple undirected graph $G$ on $n\ge2$ vertices, every execution halts within $K(n+1)^d$ bit operations and outputs a nonempty proper vertex set $S$. For each fixed input graph,
--
--
--   $$
--
--    \Pr\!\left[\varphi_G(S)\le C\operatorname{OPT}(G)\right]\ge\frac23,
--    \qquad
--    \operatorname{OPT}(G)=\min_{\varnothing\ne T\subsetneq V(G)}\varphi_G(T),
--    \qquad
--    \varphi_G(T)=\frac{|E(T,V(G)\setminus T)|}{|T|\,|V(G)\setminus T|}.
--
--   $$
--
--
--   The same machine and constants must work for all these graphs.
--
--   The vertex set is $V(G)=\{1,\ldots,n\}$. The input consists of $n$ in binary and the explicit symmetric $n\times n$ Boolean adjacency matrix with zero diagonal. Each edge is an unordered pair of distinct vertices and has unit capacity; there are no parallel edges, additional weights or demand inputs. All finite simple undirected graphs with $n\ge2$ are allowed, including disconnected graphs, isolated vertices and graphs with no edges.
--
--   For a set $T$, the boundary $E(T,V(G)\setminus T)$ consists of the edges with exactly one endpoint in $T$. Every edge is counted once. The denominator counts unordered vertex pairs separated by the cut, each with demand one. It is positive for every allowed nonempty proper set. Thus all objective values and the minimum are well-defined nonnegative rational numbers. The word uniform refers to these equal pair demands, not to equal degrees or to a random input graph.
--
--   The output is the length-$n$ Boolean membership vector of $S$. On every execution it must encode a nonempty proper subset. The approximation guarantee, which may fail with probability at most $1/3$, is required separately for each input graph; it is not an average over graphs. Since every output is feasible, its value is automatically at least the optimum. If the graph is disconnected, the optimum is zero, so success requires an output cut with no crossing edge, not merely an additive approximation. There is no balance requirement on the sizes of the two sides, and either a set or its complement represents the same cut value.
--
--   The machine uses independent unbiased random bits and otherwise has a fixed finite deterministic program. The total bit-operation bound holds on every possible random tape and includes reading the input, generating and processing random bits, all numerical computations and preprocessing, and writing the membership vector. There is no advice, oracle, uncharged preprocessing, exact real-arithmetic primitive or quantum computation. Intermediate numbers must have finite encodings and their manipulation is charged. The polynomial bound in $n$ is equivalent to a polynomial bound in the specified explicit input length. All constants are absolute and independent of the input; the target does not prescribe their numerical values.
--
--   The output requirement is a cut, not merely an estimate of its optimum value. The denominator is the product of cardinalities above; replacing it by degree volumes gives a different objective. General unequal pair demands, a promised balanced cut and restrictions to regular, dense or algebraically structured graph families are not part of this input model.
--
--   Give a complete Lean-checked proof that such a machine and constants exist, including output feasibility, the per-input approximation probability and the worst-case bit-time bound, or a complete Lean-checked proof of their logical negation.
--
--   A negative answer must rule out every fixed finite approximation factor and every uniform randomized polynomial-time algorithm in this model. A growing integrality gap for one linear or semidefinite relaxation does not by itself do this. Conditional inapproximability under an unproved complexity hypothesis establishes only that conditional assertion, with its assumptions and randomized-algorithm implications stated explicitly.
--
--   A factor growing with $n$, an additive-error estimate, a number without a cut, or a result only on a special graph class does not establish the positive target. Results for arbitrary weighted capacities or demands must be shown to cover the selected unweighted uniform instances; hardness for a broader class alone is insufficient.
-- source:
--   TCS-7266, Constant-factor approximation for uniform Sparsest Cut, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7266. Thomas Rothvoss Lecture Notes on the ARV Algorithm for Sparsest Cut, 4 July 2016; Section 1 p. 1, uniform versus nonuniform demands; Sections 2–5, approximation presentation https://arxiv.org/abs/1607.00854v1. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean (Atlas500.GroupC.TCS7266).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7266 :
    Atlas500.GroupC.TCS7266 := by sorry
