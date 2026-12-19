-- Prove2me | Theorems.hex_e9.hex_f0.Thm_MixedPB_greedy_or_best_single_project_half_approximation
-- name    : MixedPB.greedy_or_best_single_project_half_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:17:05.674633+00:00
-- url     : https://prove2.me/theorems/e9f00e71-2779-544c-98fe-cd8f1415d647
-- title:
--   Greedy or the best single project: a 1/2-approximation of welfare
-- statement:
--   Let $I$ be a participatory budgeting instance with cost satisfaction, so the utilitarian welfare of an outcome is $uw(S)=\sum_{p\in S}|N_p|\,c(p)$. Fix a rule budget $B$ with $0<B\le B_I$ (where $B_I$ is the instance budget), and assume, as in the classical knapsack setting, that **every project fits into the budget on its own**: $c(p)\le B$ for all projects $p$. Let $Q$ be any outcome of $\mathrm{Greedy}(B,\emptyset)$, in either the standard or the early-stopping variant and under any tie-breaking.
--
--   Then there is a project $p$ with $c(p)\le B$ such that every feasible outcome $S$ (that is, $c(S)\le B$) satisfies
--   $$
--   uw(S)\le uw(Q)+uw(\{p\})\qquad\text{and hence}\qquad uw(S)\le 2\max\bigl(uw(Q),\,uw(\{p\})\bigr).
--   $$
--
--   In words: the better of Greedy's outcome and a suitable single project achieves at least half of the optimal utilitarian welfare. Under cost satisfaction the welfare per unit cost of a project is exactly its support $|N_p|$, so Greedy is the density-greedy algorithm for knapsack. This statement is the participatory-budgeting form of the classical "greedy or best item" $\tfrac12$-approximation, and it complements the fact that Greedy alone can have an arbitrarily small utilitarian ratio.
--
--   **Formalization Note** The project type is assumed nonempty. The rule budget appears as `B` with `0 < B ≤ I.budget`, and both Greedy variants are covered through the parameter `v : GreedyVariant`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2: Greedy rule, utilitarian ratio (def:utilitarian_ratio), efficiency up to one project and the knapsack-greedy analogy; Proposition 2.

import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

namespace MixedPB

theorem greedy_or_best_single_project_half_approximation {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (I : Instance n P) (B : ℝ) (hB : 0 < B) (hBI : B ≤ I.budget)
    (hcost : ∀ p, I.cost p ≤ B) (v : GreedyVariant) (Q : Finset P)
    (hQ : IsGreedyOutcome I v B ∅ Q) :
    ∃ p, FeasibleAt I B {p} ∧ ∀ S, FeasibleAt I B S →
      welfare I S ≤ welfare I Q + welfare I {p} ∧
      welfare I S ≤ 2 * max (welfare I Q) (welfare I {p}) := by sorry

end MixedPB
