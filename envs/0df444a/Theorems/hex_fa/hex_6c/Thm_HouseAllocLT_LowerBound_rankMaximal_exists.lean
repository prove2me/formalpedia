-- Prove2me | Theorems.hex_fa.hex_6c.Thm_HouseAllocLT_LowerBound_rankMaximal_exists
-- name    : HouseAllocLT.LowerBound.rankMaximal_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:05.058972+00:00
-- url     : https://prove2.me/theorems/fa6c690e-d52e-5382-aa01-892451302d2f
-- title:
--   Every profile admits a rank-maximal matching
-- statement:
--   Let $P=(P_1,\dots,P_n)$ be a profile of weak-order reports over $m$ objects, and let $r(P)=\max_i r_i$ be the largest report length. For a feasible matching $\mu$ (acceptable edges only, no repeated agent or object) write $s_j(\mu;P)$ for the number of agents assigned an object in their $j$-th indifference class.
--
--   Then there is a feasible matching $\mu^*$ that is **rank-maximal**: for every feasible matching $\nu$,
--
--   $$\bigl(s_1(\mu^*;P),\dots,s_{r(P)}(\mu^*;P)\bigr)\succeq_{\mathrm{lex}}\bigl(s_1(\nu;P),\dots,s_{r(P)}(\nu;P)\bigr).$$
--
--   This is the existence statement behind the benchmark $R^*_h(P)$ of equation (1): the set of feasible matchings is finite and nonempty (it contains the empty matching), so a lexicographic maximum exists.
--
--   **Formalization Note** Ranks are zero-based, `LexGE r x y` compares the first `r` entries, and `RankMaximal P μ` requires feasibility together with this comparison against every feasible matching.
-- source:
--   Zhang, Zhao, Xu, Xi, Zhao, Optimal Truthful Approximation for House Allocation and Rank-Maximal Matchings with Ties, STOC 2027 submission #174, §2, PDF p.6 (printed p.4): definition of rank-maximal matchings and the shared signature (s*_1(P),...,s*_{r(P)}(P)); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/174.pdf

import Definitions.hex_8f.hex_bc.Def_HouseAllocLT_LowerBound_RankMaximal

open scoped BigOperators

namespace HouseAllocLT.LowerBound

/-- §2, PDF p.6 (printed p.4): finite lexicographic maxima exist, so every profile admits a
rank-maximal matching (the empty matching is feasible). -/
theorem rankMaximal_exists {n m : ℕ} (P : Profile n m) : ∃ μ, RankMaximal P μ := by sorry

end HouseAllocLT.LowerBound
