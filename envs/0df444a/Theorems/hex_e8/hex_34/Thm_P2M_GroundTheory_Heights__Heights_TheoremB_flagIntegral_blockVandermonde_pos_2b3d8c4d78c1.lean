-- Prove2me | Theorems.hex_e8.hex_34.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_blockVandermonde_pos_2b3d8c4d78c1
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_blockVandermonde_pos_2b3d8c4d78c1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:30.392905+00:00
-- url     : https://prove2.me/theorems/e8341229-c717-560f-8bcf-f17679e67fa8
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B flag Integral block Vandermonde pos 2b3d8c4d78c1: P2 M Ground Theory Heights  Heights Theorem B flag Integral block Vandermonde pos 2b3d8c4d78c1
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B flag Integral block Vandermonde pos 2b3d8c4d78c1 construction uses the P2 M Ground Theory Heights  Heights Theorem B flag Integral block Vandermonde pos 2b3d8c4d78c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTermC.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PTermC.lean#L17-L26

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_40.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTermC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology

theorem P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_blockVandermonde_pos_2b3d8c4d78c1 (f N : ℕ) :
    0 < RestTerms.flagIntegral f N (RestTerms.blockVandermonde f N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«flagIntegral_blockVandermonde_pos» := P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_blockVandermonde_pos_2b3d8c4d78c1
