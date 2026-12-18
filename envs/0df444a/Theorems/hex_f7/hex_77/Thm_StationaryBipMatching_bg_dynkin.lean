-- Prove2me | Theorems.hex_f7.hex_77.Thm_StationaryBipMatching_bg_dynkin
-- name    : StationaryBipMatching.bg_dynkin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:33.393549+00:00
-- url     : https://prove2.me/theorems/f7771db7-b511-5dc7-96e8-e43c6e11b347
-- title:
--   Generator comparison for Greedy-TOP/BOT
-- statement:
--   Let $E$ be a set of edges and $r \ge 0$ reference rewards with $r_j \le r_{i,j}$ whenever $(i,j) \in E$. Let $W$ be a monotone bounded function on the state space of the comparison chain with $n+1$ $\mathrm{BOT}$ sub-queues, and suppose that for every state $y$
--   $$c - \eta - \sum_j \gamma_j r_j\,\mathbf 1[\text{some kept neighbour queue of } j \text{ is non-empty in } y] \le (\mathcal G W)(y),$$
--   where $\mathcal G$ is the generator of the comparison chain. Then the Greedy-TOP/BOT rule on $E$ satisfies
--   $$\mathrm{Gain}(\mathrm{GreedyTopBot}_E) \ge c - \eta.$$
--
--   The comparison chain removes nodes at least as fast as the real system does. Monotone test functions therefore transfer the drift inequality, and Dynkin's formula with averaging gives the reward bound.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Section 3.2 (weakly correlated chains, pp. 13-16); Dynkin comparison as in Section 2

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Dynkin comparison for Balanced Greedy with kept edges `E`: a bounded monotone test function
`W` of the labelled queue state whose comparison-chain drift is at least `c − η − F`, where
`F = Σ_j γ_j r_j 1[some kept neighbour of j is available]`, certifies `Gain ≥ c − η`. -/
theorem bg_dynkin {m k : ℕ} (M : Market m k) (E : Fin m → Fin k → Prop) (r : Fin k → ℝ)
    (hr0 : ∀ j, 0 ≤ r j) (hrE : ∀ i j, E i j → r j ≤ M.reward i j) (n : ℕ)
    (W : CmpState m n → ℝ) (C c η : ℝ) (hW : Monotone W) (hWb : ∀ y, |W y| ≤ C)
    (hG : ∀ y, c - η - cmpAvail (fun j => M.onRate j * r j) E y ≤
      cmpGen M.offRate M.patience M.onRate E n W y) :
    ((c - η : ℝ) : EReal) ≤ M.gain (rulePolicy M (greedyTopBot E)) := by sorry

end StationaryBipMatching
