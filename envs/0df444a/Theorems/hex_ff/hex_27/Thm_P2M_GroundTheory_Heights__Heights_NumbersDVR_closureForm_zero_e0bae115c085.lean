-- Prove2me | Theorems.hex_ff.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_zero_e0bae115c085
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_zero_e0bae115c085
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:53:47.669801+00:00
-- url     : https://prove2.me/theorems/ff274eba-96ef-4a62-80a7-7c94c5fc0178
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR closure Form zero e0bae115c085: P2 M Ground Theory Heights  Heights Numbers DVR closure Form zero e0bae115c085
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR closure Form zero e0bae115c085 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR closure Form zero e0bae115c085 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L217-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L217-L219

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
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
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {K : Type} {ι : K → Type} {R : Type} [CommRing R] {M M' m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_zero_e0bae115c085 (h : MRing (bundleIdx (bundleIdx ι M) M') R) (F : Fin m → MRing ι R) :
    closureForm M M' h F (Fin.castAdd m 0) = h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«closureForm_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_closureForm_zero_e0bae115c085
