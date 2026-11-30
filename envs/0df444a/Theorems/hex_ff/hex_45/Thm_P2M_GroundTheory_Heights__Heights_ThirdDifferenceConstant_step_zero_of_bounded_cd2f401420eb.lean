-- Prove2me | Theorems.hex_ff.hex_45.Thm_P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_step_zero_of_bounded_cd2f401420eb
-- name    : P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_step_zero_of_bounded_cd2f401420eb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:28.34329+00:00
-- url     : https://prove2.me/theorems/ff453606-47fe-5f49-a56e-8a83dcc8bc8a
-- title:
--   P2 M Ground Theory Heights  Heights Third Difference Constant step zero of bounded cd2f401420eb: P2 M Ground Theory Heights  Heights Third Difference Constant step zero of bounded cd2f401420eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Third Difference Constant step zero of bounded cd2f401420eb construction uses the P2 M Ground Theory Heights  Heights Third Difference Constant step zero of bounded cd2f401420eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PThirdDifferenceConstant.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PThirdDifferenceConstant.lean#L7-L18

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_d9.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PThirdDifferenceConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights

theorem P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_step_zero_of_bounded_cd2f401420eb (u v K : ℝ)
    (h : ∀ n : ℕ, |u + n * v| ≤ K) : v = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ThirdDifferenceConstant».«step_zero_of_bounded» := P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_step_zero_of_bounded_cd2f401420eb
