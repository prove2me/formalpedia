-- Prove2me | Theorems.hex_ef.hex_31.Thm_MixedPB_standard_greedy_utilitarian_ratio_can_be_arbitrarily_small
-- name    : MixedPB.standard_greedy_utilitarian_ratio_can_be_arbitrarily_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:15:38.213789+00:00
-- url     : https://prove2.me/theorems/ef3103ad-f4c5-5ea1-992d-9eddb51d52f4
-- title:
--   The utilitarian ratio of Greedy can be arbitrarily small
-- statement:
--   The standard Greedy rule (Section 2) iteratively selects an affordable project with the largest number of supporters $|N_p|$, with arbitrary tie-breaking, until no affordable project remains. Under cost satisfaction the utilitarian welfare of an outcome is $uw(S)=\sum_{p\in S}|N_p|\,c(p)$, and the **utilitarian ratio** of $S$ is $uw(S)/uw(\hat P)$, where $\hat P$ is a welfare-maximizing feasible outcome.
--
--   **Theorem.** For every $\varepsilon>0$ there is an instance $I$ with $n=2$ voters and two projects, and a feasible outcome $S_{\mathrm{opt}}$ with $uw(S_{\mathrm{opt}})>0$, such that $\mathrm{Greedy}(B,\emptyset)$ has at least one outcome, and every outcome $Q$ of $\mathrm{Greedy}(B,\emptyset)$, under any tie-breaking, satisfies
--   $$
--   uw(Q)\le \varepsilon\cdot uw(S_{\mathrm{opt}}).
--   $$
--   Consequently the utilitarian ratio of Greedy is not bounded below by any positive constant.
--
--   The paper notes that, like the simplest greedy algorithm for knapsack, Greedy is always *efficient up to one project* (Proposition 2). This theorem shows that the analogy goes further: as for the knapsack greedy without its best-single-item fix, the utilitarian ratio itself can be arbitrarily small. Efficiency up to one project therefore gives no constant-factor welfare guarantee.
--
--   **Formalization Note** The instance has budget $B=1$, a cheap project of cost $\delta=\min(\varepsilon/2,1/2)$ approved by both voters, and a project of cost $1$ approved by one voter; $S_{\mathrm{opt}}$ is the expensive project. Greedy outcomes are the run relation `IsGreedyOutcome I .standard I.budget ∅ Q`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2: Greedy rule, Definition of the utilitarian ratio (def:utilitarian_ratio) and the remark that Greedy, like the simplest knapsack greedy, is efficient up to one project (Proposition 2).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

namespace MixedPB

theorem standard_greedy_utilitarian_ratio_can_be_arbitrarily_small :
    ∀ ε : ℝ, 0 < ε → ∃ (I : Instance 2 (Fin 2)) (Sopt : Finset (Fin 2)),
      FeasibleAt I I.budget Sopt ∧ 0 < welfare I Sopt ∧
      (∃ Q, IsGreedyOutcome I .standard I.budget ∅ Q) ∧
      ∀ Q, IsGreedyOutcome I .standard I.budget ∅ Q → welfare I Q ≤ ε * welfare I Sopt := by sorry

end MixedPB
