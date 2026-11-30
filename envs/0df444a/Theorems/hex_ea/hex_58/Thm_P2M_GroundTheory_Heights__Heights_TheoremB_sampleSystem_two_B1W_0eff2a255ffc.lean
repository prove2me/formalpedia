-- Prove2me | Theorems.hex_ea.hex_58.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_B1W_0eff2a255ffc
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_B1W_0eff2a255ffc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:01:40.240651+00:00
-- url     : https://prove2.me/theorems/ea58af3b-9924-4f3a-9664-2c82b7572f04
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B sample System two B1 W 0eff2a255ffc: P2 M Ground Theory Heights  Heights Theorem B sample System two B1 W 0eff2a255ffc
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B sample System two B1 W 0eff2a255ffc construction uses the P2 M Ground Theory Heights  Heights Theorem B sample System two B1 W 0eff2a255ffc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L754-L758
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L754-L758

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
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
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule

theorem P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_B1W_0eff2a255ffc : (sampleSystem 2 (by norm_num)).thresholdB 1 = 40 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«sampleSystem_two_B1W» := P2M_GroundTheory_Heights__Heights_TheoremB_sampleSystem_two_B1W_0eff2a255ffc
