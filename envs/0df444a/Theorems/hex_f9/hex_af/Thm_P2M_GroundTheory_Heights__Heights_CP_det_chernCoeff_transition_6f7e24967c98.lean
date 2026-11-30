-- Prove2me | Theorems.hex_f9.hex_af.Thm_P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_transition_6f7e24967c98
-- name    : P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_transition_6f7e24967c98
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:51:19.114964+00:00
-- url     : https://prove2.me/theorems/f9afb340-2732-5f09-945e-efce6852df4c
-- title:
--   P2 M Ground Theory Heights  Heights CP det chern Coeff transition 6f7e24967c98: P2 M Ground Theory Heights  Heights CP det chern Coeff transition 6f7e24967c98
-- statement:
--   The P2 M Ground Theory Heights  Heights CP det chern Coeff transition 6f7e24967c98 construction uses the P2 M Ground Theory Heights  Heights CP det chern Coeff transition 6f7e24967c98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L202-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyTransition.lean#L202-L207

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

theorem P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_transition_6f7e24967c98 (i j : Fin (N + 1)) {z : Fin N → ℂ} (hz : chartVec i z j ≠ 0) :
    (chernCoeff i z).det =
      (Complex.normSq (transitionJac i j z).det : ℂ) * (chernCoeff j (transition i j z)).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«det_chernCoeff_transition» := P2M_GroundTheory_Heights__Heights_CP_det_chernCoeff_transition_6f7e24967c98
