-- Prove2me | Theorems.hex_f2.hex_39.Thm_LogUtilityMarketMaker_proposition_4_1
-- name    : LogUtilityMarketMaker.proposition_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:10.159282+00:00
-- url     : https://prove2.me/theorems/f239f323-381f-5df3-a47b-f7b739c0b4e2
-- title:
--   Proposition 4.1 (corrected: $N\ge2$) — pricing one interval security needs all $N$ queries on some input
-- statement:
--   Let $N\ge2$ and $C_0>0$. Let $A$ be a deterministic adaptive algorithm that, given an interval $J$, queries entries of the state $q$ (a decision tree for each $J$) and outputs the CLUM price $C(q')-C(q)$ of one share of $I_J$ correctly for every integral state $q$ and every interval $J$. Then on some input $(q,J)$ the algorithm queries all $N$ entries of $q$. Hence pricing a single interval security with only query access to $q$ takes $\Omega(N)$ queries.
--
--   Differences from the source:
--   - correction: any number N of outcomes → N ≥ 2; reason: for N = 1 the only interval is J = {0} and C(q + 1) − C(q) = 1 for every q, so the tree that outputs 1 without querying is correct and the claim fails
--   - reading: computational complexity Ω(N) → every correct deterministic query algorithm queries all N distinct entries of q on some input; reason: the proof bounds the number of entries read (max T(A,q,J) < N gives an unread index); an explicit bound N implies Ω(N)
--   - generalization: correct pricing for every state q (the proof perturbs q_j by a real δ > 0) → correctness required only on integral states q ∈ ℕ^N; reason: an algorithm correct on all real states restricts to one correct on integral states with the same queries, so the Lean statement implies the real-input one
--   - encoding: a deterministic algorithm with query access to q that knows N, C₀ and J → a family J ↦ QAlgorithms.DecisionTree (Fin N) ℕ ℝ, outcomes indexed 0, …, N − 1; reason: a deterministic adaptive query algorithm is a decision tree; Section 4.1 indexes outcomes from 0
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Proposition 4.1, PDF p. 7

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_61.hex_ba.Def_LogUtilityMarketMaker_IntervalMarket

namespace LogUtilityMarketMaker

/-- arXiv:2510.12952v1, Proposition 4.1 (PDF p. 7): with `N ≥ 2` outcomes and initial cost
`C₀ > 0`, let `A` be a deterministic adaptive query algorithm — for each interval `J` a decision
tree that queries entries of `q` — which outputs the correct CLUM price `C(q + 1_J) − C(q)` of one
share of `I_J` for every state `q` and every interval `J`. Then on some input `(q, J)` it queries
all `N` entries of `q`; so pricing a single interval security needs `Ω(N)` queries. -/
theorem proposition_4_1 (N : ℕ) (hN : 2 ≤ N) (C0 : ℝ) (hC0 : 0 < C0)
    (A : Interval N → QAlgorithms.DecisionTree (Fin N) ℕ ℝ)
    (hA : ∀ (J : Interval N) (q : Fin N → ℕ), (A J).eval q = intervalPrice C0 q J) :
    ∃ (J : Interval N) (q : Fin N → ℕ), queriedSet (A J) q = Finset.univ := by sorry

end LogUtilityMarketMaker
