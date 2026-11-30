-- Prove2me | Theorems.hex_e7.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberJoinRight_midDeg_sub_70e7201c816c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberJoinRight_midDeg_sub_70e7201c816c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:59.696401+00:00
-- url     : https://prove2.me/theorems/e73b2ed5-3436-4114-a31d-5d99ad99becb
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Join Right mid Deg sub 70e7201c816c: P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Join Right mid Deg sub 70e7201c816c
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Join Right mid Deg sub 70e7201c816c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Join Right mid Deg sub 70e7201c816c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumJoinRight.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumJoinRight.lean#L29-L32

import Mathlib
import Definitions.hex_92.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreTer
import Definitions.hex_27.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreBis
import Definitions.hex_f9.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreAlt
import Definitions.hex_4f.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_JoinCoordCompMidSwapVars
import Definitions.hex_e0.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPairNumJoinRight
import Theorems.hex_92.hex_67.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_joinCoord_comp_midSwapVars_891c476abcbd
import Theorems.hex_54.hex_70.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_midSwapVars_fst_4649e352150a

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
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord midDeg midVar assocDeg assocVar midSwapBlocks midSwapVars
  midSwapVars_fst joinCoord_comp_midSwapVars)
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberJoinRight
variable {K K' K₂ : Type} {ι : K → Type} {ι' : K' → Type} {ι₂ : K₂ → Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberJoinRight_midDeg_sub_70e7201c816c (a b : K ⊕ K' → ℤ) :
    midDeg (K₂ := K₂) a - midDeg (K₂ := K₂) b = midDeg (K₂ := K₂) (a - b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PairNumberJoinRight».«midDeg_sub» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberJoinRight_midDeg_sub_70e7201c816c
