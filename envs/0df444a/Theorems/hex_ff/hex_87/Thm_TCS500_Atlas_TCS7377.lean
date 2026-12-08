-- Prove2me | Theorems.hex_ff.hex_87.Thm_TCS500_Atlas_TCS7377
-- name    : TCS500.Atlas.TCS7377
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:52:36.596997+00:00
-- url     : https://prove2.me/theorems/ff8725ae-61b3-53f8-93bb-cb962c38b9ee
-- title:
--   Truly subquadratic exact Euclidean bipartite matching (TCS-7377)
-- statement:
--   Does there exist a uniform algorithm and absolute constants $\delta,C>0$ that, for every $n\ge1$ and every pair of labelled planar point lists $R=(r_1,\ldots,r_n)$, $B=(b_1,\ldots,b_n)$, returns a permutation $\pi\in S_n$ minimizing $\sum_{i=1}^n\|r_i-b_{\pi(i)}\|_2$, using at most $Cn^{2-\delta}$ operations in the real-arithmetic model below, with probability at least $2/3$ on each input? Deterministic algorithms qualify. Coordinates are arbitrary real numbers and there is no separation, spread or grid promise.
--
--   The input consists of the two explicit lists of coordinate pairs in $\mathbb R^2$; coincident points remain distinct labelled objects. A feasible matching pairs each red label with exactly one blue label and conversely. Its edge length is $\|(x,y)-(u,v)\|_2=\sqrt{(x-u)^2+(y-v)^2}$. The output is the list of matched labels, and any minimizer is acceptable when several matchings tie. Squared Euclidean lengths define a different objective.
--
--   The editorial computational convention is a uniform real RAM with exact addition, subtraction, multiplication, division by a nonzero value, comparison and nonnegative square root, each costing one operation. Reading or writing one register, branching, and drawing a fair random bit also cost one. Integer registers are used for addressing and ordinary control; no operation extracts an arbitrarily long binary expansion of a real in one step. Input reals are accessed as atomic coordinates, so this is an arithmetic-operation question rather than a finite-bit encoding theorem. The program is finite and independent of the input size.
--
--   The stated operation bound is worst-case over inputs and random choices; success probability refers only to the algorithm's coins on each fixed input. A successful output must attain the exact minimum, not merely an approximation to its cost. This bounded-error convention explicitly resolves the imported draft's unspecified randomization convention. The exponent improvement and constant must be independent of all coordinates, including the ratio between largest and smallest nonzero distances. An estimate containing an uncontrolled coordinate-dependent factor does not meet the bound. No preprocessing of a supplied table of all red-blue distances is free: the given input has only $4n$ real coordinates.
--
--   The uniform program may name finitely many rational scalar constants and integer constants. It can form other scalars using the listed arithmetic instructions. Integer registers support ordinary arithmetic and comparisons for indexing, including integer quotient and remainder. Reading an input cell and writing an output entry are separate operations.
--
--   Give a complete Lean-checked proof of existence of an algorithm with the displayed operation and success guarantees, or a Lean-checked refutation in this specified model. A positive answer includes exact optimality on the successful event and one fixed exponent improvement for every input. A negative answer must exclude every such algorithm and every positive fixed improvement, rather than exhibit a bad case for a particular method. Approximate matching, a guarantee only for random point sets, or a grid-dependent time bound does not establish the proposition.
-- source:
--   TCS-7377, Truly subquadratic exact Euclidean bipartite matching, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7377. Pankaj K. Agarwal; Sharath Raghvendra; Pouyan Shirzadian; Rachita Sowle An Improved ε-Approximation Algorithm for Geometric Bipartite Matching, Introduction, matching definitions and Theorem 1; full proceedings PDF checked. https://doi.org/10.4230/LIPIcs.SWAT.2022.6. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/RealPrograms.lean (Atlas500.B.tcs7377).

import Definitions.hex_11.hex_60.Def_TCS500_B_Geometry

theorem TCS500.Atlas.TCS7377 :
    Atlas500.B.tcs7377 := by sorry
