-- Prove2me | Theorems.hex_e5.hex_0a.Thm_KeychainProblem_scenario_reward_gap
-- name    : KeychainProblem.scenario_reward_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:41:11.482963+00:00
-- url     : https://prove2.me/theorems/e50a7bfe-a142-5b9b-ab23-e7840460d98a
-- title:
--   Promise hardness for the Bayes reward of probabilistic scenarios
-- statement:
--   Fix a rational $0<\epsilon<1/4$ and assume $P\ne NP$. No deterministic polynomial-time test distinguishes all valid probabilistic scenario instances in the following two cases:
--   $$
--   \operatorname{OPT}(I)\ge (4064-\epsilon)/3048,\qquad
--   \operatorname{OPT}(I)\le (4063+\epsilon)/3048.
--   $$
--   The test may answer arbitrarily between these thresholds. This is the reward gap obtained by the balanced-clause construction.
-- source:
--   Deo-Campo Vuong et al., The Keychain Problem, https://arxiv.org/abs/2509.06187v2, Appendix E.4, pp. 39–41, especially the complete and sound bounds at the end of p. 41.

import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
open KeychainProblem

theorem KeychainProblem.scenario_reward_gap (hP : PneNP) (e : ℚ)
    (he : 0 < e) (he' : e < 1 / 4) :
    ¬ ∃ D : List Bool → List Bool, PolyTime D ∧ ∀ I : ScenInst, I.Valid →
      (((4064 - e : ℚ) / 3048 : ℝ) ≤ scenOPT I → D I.code.enc = [true]) ∧
      (scenOPT I ≤ ((4063 + e : ℚ) / 3048 : ℝ) → D I.code.enc ≠ [true]) := by sorry
