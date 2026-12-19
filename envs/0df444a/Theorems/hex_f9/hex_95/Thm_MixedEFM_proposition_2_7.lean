-- Prove2me | Theorems.hex_f9.hex_95.Thm_MixedEFM_proposition_2_7
-- name    : MixedEFM.proposition_2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-18T16:32:49.385771+00:00
-- url     : https://prove2.me/theorems/f99571aa-6b7f-54c2-a96c-f4bfe8373a5a
-- title:
--   Proposition 2.7 — EF1 and envy-freeable allocation of objective chores
-- statement:
--   For every finite additive instance in which every item is strictly negative for every agent, Algorithm 1 has an execution whose complete allocation is EF1 and envy-freeable. On canonical binary codes of rational instances with at least one agent, a uniform polynomial-time function computes an EF1 and envy-freeable allocation whenever every item is an objective chore.
--
--   Differences from the source:
--   - encoding: polynomial-time computation for rational utilities → a total CookPvsNP.PolyTimeComputable function on canonical binary codes, required correct on instances with at least one agent; reason: explicit machine model and input/output coding; the paper has n ≥ 1 agents.
-- source:
--   arXiv:2511.04891v2, Proposition 2.7, p. 8 (proof and Algorithm 1 on pp. 8-9)

import Definitions.hex_24.hex_d2.Def_MixedEFM_ChoreExecution

namespace MixedEFM

/-- Proposition 2.7 (arXiv:2511.04891v2, p.8): objective chores admit an EF1 and
envy-freeable allocation, produced by Algorithm 1; for rational utilities a uniform binary
algorithm computes one in polynomial time. -/
theorem proposition_2_7 :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item),
      (∀ i g, I.value i g < 0) →
      ∃ A : Allocation Agent Item, Nonempty (ChoreExecution I A) ∧
        Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A) ∧
    RatInstance.HasPolytimeSelector (fun I A =>
      (∀ i g, I.value i g < 0) →
        Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A) := by sorry

end MixedEFM
