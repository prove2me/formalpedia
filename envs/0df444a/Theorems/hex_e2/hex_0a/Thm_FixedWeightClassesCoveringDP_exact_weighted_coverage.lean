-- Prove2me | Theorems.hex_e2.hex_0a.Thm_FixedWeightClassesCoveringDP_exact_weighted_coverage
-- name    : FixedWeightClassesCoveringDP.exact_weighted_coverage
-- status  : Open
-- author  : @hao jia
-- created : 2026-11-30T13:09:56.219361+00:00
-- url     : https://prove2.me/theorems/e20a1a7f-989b-5b0d-998b-651d57da3cb6
-- title:
--   Exact covering DP for finitely many explicit seed-weight classes
-- statement:
--   For M explicit coordinates (M may be zero) and k classes of explicitly listed finite seeds with distinct positive rational per-seed masses p_j and Σ_j N_j p_j=1, allow each deterministic seed an arbitrary adaptive next-coordinate/output policy on coordinate-answer histories, with at most q queries (repeats count). For rational α,β∈[0,1], the candidate asserts that AdaptiveFeasible is equivalent to PlanFeasible and to DPFeasible. The reduction uses each seed's all-zero path: seeds accepting on zero contribute a=Σ_j p_j r_j≤α; the remaining class-j seeds number n_j=N_j−r_j. For any marked coordinate i, a seed can improve over its zero-path output only if i occurs on that path, so its success mass is at most a+Σ_j p_j c_{ij}. Hence every coordinate needs Σ_j p_j c_{ij}≥1−a−β. Padding each nonaccepting seed's zero-path set with unused coordinates and accepting on any hit yields a distinct-coordinate plan with q'=min(q,M) checks per seed, without increasing false positives. The DP chooses a, then per-coordinate c_j∈{0,…,n_j} meeting the exact rational threshold, and accepts iff cumulative coverage reaches (q'n_j)_j after M steps. Budgets above M are capped; M=0 is included. The minimum is the least feasible q in {0,…,M}. Let P=∏_j(N_j+1), Q=∏_j(MN_j+1), and L charge M and all seeds as explicit records plus binary numerator/denominator lengths of weights and α,β. The defined full-enumeration count charges accepted-count/budget visits and each states.card×coverageBox.card candidate pair. The asserted bound is (M+1)^2 P^2 Q+(M+1)P≤(L+1)^(4k+3). This is an abstract count of candidate pairs; binary rational-operation and ordered-set implementation costs need the separately described fixed-k polynomial overhead. The equivalence and bound remain open, and no NEXP separation or originality claim is made.
-- source:
--   Research candidate event P03:322; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-29/P03v220261129T133730Z01-P03v220261129T133730Z01.jsonl line 1.

import Definitions.hex_ca.hex_e9.Def_Def_FixedWeightClassesCoveringDP

theorem FixedWeightClassesCoveringDP.exact_weighted_coverage : FixedWeightClassesCoveringDP.ExactDecisionAndMinimum := by sorry
