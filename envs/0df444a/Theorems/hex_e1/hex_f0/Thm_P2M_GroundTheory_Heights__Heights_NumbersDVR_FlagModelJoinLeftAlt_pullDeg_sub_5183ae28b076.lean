-- Prove2me | Theorems.hex_e1.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_pullDeg_sub_5183ae28b076
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_pullDeg_sub_5183ae28b076
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:03:24.061054+00:00
-- url     : https://prove2.me/theorems/e1f00955-9d5e-5b42-83f6-cc11659e99d8
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt pull Deg sub 5183ae28b076: P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt pull Deg sub 5183ae28b076
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt pull Deg sub 5183ae28b076 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Flag Model Join Left Alt pull Deg sub 5183ae28b076 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinLeft.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagModelJoinLeft.lean#L26-L29

import Mathlib
import Definitions.hex_60.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ExSub
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_85.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisSide
import Definitions.hex_27.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreBis
import Definitions.hex_b7.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagModelJoinLeft
import Theorems.hex_8d.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_pullDeg_sub_2c1b4682dd90

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord pullDeg liftVar assocDeg assocVar FlagModel)
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagModelJoinLeftAlt
variable {K K' K₂ : Type} {ι : K → Type} {ι' : K' → Type} {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_pullDeg_sub_5183ae28b076 (a b : K → ℤ) :
    pullDeg (K' := K') a - pullDeg (K' := K') b = pullDeg (K' := K') (a - b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«FlagModelJoinLeftAlt».«pullDeg_sub» := P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagModelJoinLeftAlt_pullDeg_sub_5183ae28b076
