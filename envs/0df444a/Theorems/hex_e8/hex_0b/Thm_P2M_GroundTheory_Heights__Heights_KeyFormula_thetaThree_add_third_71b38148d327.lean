-- Prove2me | Theorems.hex_e8.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_thetaThree_add_third_71b38148d327
-- name    : P2M_GroundTheory_Heights__Heights_KeyFormula_thetaThree_add_third_71b38148d327
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T03:26:40.802454+00:00
-- url     : https://prove2.me/theorems/e80bdafe-9485-4ba2-afe4-ef3b8f996766
-- title:
--   P2 M Ground Theory Heights  Heights Key Formula theta Three add third 71b38148d327: P2 M Ground Theory Heights  Heights Key Formula theta Three add third 71b38148d327
-- statement:
--   The P2 M Ground Theory Heights  Heights Key Formula theta Three add third 71b38148d327 construction uses the P2 M Ground Theory Heights  Heights Key Formula theta Three add third 71b38148d327 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ThetaKeyFormula/ThetaThreeFamLinearIndependent.lean#L192-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ThetaKeyFormula/ThetaThreeFamLinearIndependent.lean#L192-L196

import Mathlib
import Definitions.hex_a5.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_RigSymFormTauINontrivial
import Definitions.hex_a3.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ThetaKeyFormula_ThetaThreeFamLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Real MeasureTheory intervalIntegral Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_KeyFormula_thetaThree_add_third_71b38148d327 (ν : ℕ) (w : ℂ) : thetaThree ν (w + 1 / 3) = zeta3 ^ ν * thetaThree ν w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«KeyFormula».«thetaThree_add_third» := P2M_GroundTheory_Heights__Heights_KeyFormula_thetaThree_add_third_71b38148d327
