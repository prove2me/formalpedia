-- Prove2me | Theorems.hex_df.hex_63.Thm_P2M_GroundTheory_Heights__Heights_CP_chernForm_transition_63ae19d2cbe5
-- name    : P2M_GroundTheory_Heights__Heights_CP_chernForm_transition_63ae19d2cbe5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:31.47244+00:00
-- url     : https://prove2.me/theorems/df63b400-5e06-40a6-9afa-60014cd968ff
-- title:
--   P2 M Ground Theory Heights  Heights CP chern Form transition 63ae19d2cbe5: P2 M Ground Theory Heights  Heights CP chern Form transition 63ae19d2cbe5
-- statement:
--   The P2 M Ground Theory Heights  Heights CP chern Form transition 63ae19d2cbe5 construction uses the P2 M Ground Theory Heights  Heights CP chern Form transition 63ae19d2cbe5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L174-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L174-L181

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_4d.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyTransition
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
open scoped ComplexConjugate Matrix
open Set
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_chernForm_transition_63ae19d2cbe5 (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0)
    (ξ η : Fin N → ℂ) :
    ∑ a, ∑ b, chernCoeff i z a b * ξ a * conj (η b) =
      ∑ a, ∑ b, chernCoeff j (transition i j z) a b * fderiv ℂ (transition i j) z ξ a *
        conj (fderiv ℂ (transition i j) z η b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«chernForm_transition» := P2M_GroundTheory_Heights__Heights_CP_chernForm_transition_63ae19d2cbe5
