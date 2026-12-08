-- Prove2me | Theorems.hex_fe.hex_4c.Thm_TCS500_Atlas_TCS7378
-- name    : TCS500.Atlas.TCS7378
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:40.050763+00:00
-- url     : https://prove2.me/theorems/fe4ce443-f1e3-5ea3-a3eb-69ed5b47806f
-- title:
--   Asymptotically optimal algorithms for random three-dimensional assignment (TCS-7378)
-- statement:
--   Is there a uniform polynomial-time algorithm $A$ and a deterministic sequence $\eta_n\ge0$ with $\eta_n\to0$ such that, for an $n\times n\times n$ array of independent mean-one exponential costs, $A$ returns permutations $\pi,\sigma\in S_n$ satisfying
--
--   $$
--   \Pr\!\left[\sum_{i=1}^n C_{i,\pi(i),\sigma(i)}\le(1+\eta_n)\operatorname{OPT}(C)\right]\longrightarrow1?
--   $$
--
--    The dimension is exactly three and the assignment is axial, as defined below.
--
--   Write $[n]=\{1,\ldots,n\}$ and $S_n$ for its permutations. The $n^3$ input coordinates $C_{ijk}$ are mutually independent with $\Pr[C_{ijk}>t]=e^{-t}$ for $t\ge0$. A feasible assignment is the set of $n$ triples $(i,\pi(i),\sigma(i))$; each label in each coordinate position occurs once. Define $\operatorname{OPT}(C)=\min_{\pi,\sigma\in S_n}\sum_i C_{i,\pi(i),\sigma(i)}$. It is positive with probability one. The question concerns approximation to the realized optimum of the same array, not to its expectation.
--
--   The array is explicitly accessible in random-access memory, with each real entry read at unit cost. Use exact real arithmetic with addition, subtraction, multiplication, nonzero division and comparison, ordinary indexing and fair random bits, each at unit cost. No unit-cost operation exposes infinitely many bits of an input real. A finite program must run in at most $Cn^c$ operations on every nonnegative input and every random tape, for some absolute constants $C,c$. Polynomial time in $n$ is also polynomial in the array length $n^3$. The algorithm always returns two permutations; its approximation guarantee is only probabilistic. This explicitly chosen arithmetic model does not claim a bit-complexity result for finitely rounded costs.
--
--   Probability is jointly over the independent input array and any internal coins, taken independently. No success guarantee is required for each individual array. The same algorithm works for all $n$; $\eta_n$ is independent of the realized costs and no particular convergence rate is prescribed. Thus a scheme giving a separate algorithm for every fixed accuracy does not by itself state the required single polynomial-time, vanishing-relative-error guarantee.
--
--   The planar three-dimensional assignment problem imposes one chosen entry on each axis-parallel line and selects $n^2$ entries. That is a different feasible set. This card instead imposes one entry in each coordinate plane and selects $n$ entries.
--
--   Give a complete Lean-checked affirmative proof supplying the algorithm, polynomial bound, vanishing error sequence and probability limit, or a complete Lean-checked proof that no such algorithm exists in the stated model. Bounding the optimum's expected value, giving a constant approximation factor, or obtaining an $n^{o(1)}$ factor does not suffice for a factor tending to one. A runtime or quality guarantee confined to the planar variant does not answer this axial question.
-- source:
--   TCS-7378, Asymptotically optimal algorithms for random three-dimensional assignment, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7378. Alan Frieze; Gregory B. Sorkin Efficient algorithms for three-dimensional axial and planar random assignment problems, Sections 1–2, axial constraints (1), and conclusions; version 3 dated 8 October 2013. https://arxiv.org/abs/1008.0390v3. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/UnboundedReal.lean (Atlas500.GroupC.UnboundedReal.randomAssignment).

import Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms

theorem TCS500.Atlas.TCS7378 :
    Atlas500.GroupC.UnboundedReal.randomAssignment := by sorry
