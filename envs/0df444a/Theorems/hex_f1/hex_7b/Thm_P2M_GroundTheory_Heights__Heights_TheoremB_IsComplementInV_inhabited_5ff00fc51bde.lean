-- Prove2me | Theorems.hex_f1.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_IsComplementInV_inhabited_5ff00fc51bde
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_IsComplementInV_inhabited_5ff00fc51bde
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:07.055484+00:00
-- url     : https://prove2.me/theorems/f17bbf16-63b7-5800-949a-ad4a6d7104a9
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B Is Complement In V inhabited 5ff00fc51bde: P2 M Ground Theory Heights  Heights Theorem B Is Complement In V inhabited 5ff00fc51bde
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B Is Complement In V inhabited 5ff00fc51bde construction uses the P2 M Ground Theory Heights  Heights Theorem B Is Complement In V inhabited 5ff00fc51bde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L816-L817
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/StatementsVolume.lean#L816-L817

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

theorem P2M_GroundTheory_Heights__Heights_TheoremB_IsComplementInV_inhabited_5ff00fc51bde : ∃ V' : Submodule ℝ (LamPoly d1), IsComplementInV d1 V' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«IsComplementInV».«inhabited» := P2M_GroundTheory_Heights__Heights_TheoremB_IsComplementInV_inhabited_5ff00fc51bde
