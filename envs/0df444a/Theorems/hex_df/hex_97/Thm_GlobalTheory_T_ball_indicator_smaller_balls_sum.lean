-- Prove2me | Theorems.hex_df.hex_97.Thm_GlobalTheory_T_ball_indicator_smaller_balls_sum
-- name    : GlobalTheory.T.ball_indicator_smaller_balls_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:43.980353+00:00
-- url     : https://prove2.me/theorems/df976ef0-903a-49f0-867a-428bfff08cf3
-- title:
--   T: ball indicator smaller balls sum
-- statement:
--   The T construction uses the ball indicator smaller balls sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallIndicatorSmallerBallsSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BallIndicatorSmallerBallsSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_34.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSum
import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ball_indicator_smaller_balls_sum : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (s S : kˣ), ValuativeRel.valuation k (s : k) ≤ ValuativeRel.valuation k (S : k) → ∃ T : Finset k, T.Nonempty ∧ (∀ t ∈ T, ValuativeRel.valuation k t ≤ ValuativeRel.valuation k (S : k)) ∧ ∀ c x : k, (GlobalTheory.PrinTwo.ball c S).indicator (1 : k → ℂ) x = ∑ t ∈ T, (GlobalTheory.PrinTwo.ball (c + t) s).indicator 1 x := by sorry
