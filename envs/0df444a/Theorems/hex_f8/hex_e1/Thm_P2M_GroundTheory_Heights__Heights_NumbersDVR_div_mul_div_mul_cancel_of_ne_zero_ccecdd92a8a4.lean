-- Prove2me | Theorems.hex_f8.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_div_mul_div_mul_cancel_of_ne_zero_ccecdd92a8a4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_div_mul_div_mul_cancel_of_ne_zero_ccecdd92a8a4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:30:34.175313+00:00
-- url     : https://prove2.me/theorems/f8e12ced-fc91-5c9b-8fcc-83c0ced01e07
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR div mul div mul cancel of ne zero ccecdd92a8a4: P2 M Ground Theory Heights  Heights Numbers DVR div mul div mul cancel of ne zero ccecdd92a8a4
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR div mul div mul cancel of ne zero ccecdd92a8a4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR div mul div mul cancel of ne zero ccecdd92a8a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocPointLoc.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpOverLocPointLoc.lean#L30-L32

import Mathlib
import Definitions.hex_1a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocPointLoc
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_ce.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocPointLoc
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
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_div_mul_div_mul_cancel_of_ne_zero_ccecdd92a8a4 {F : Type*} [Field F] (a b c w : F) (hb : b ≠ 0) :
    a / b * (b / c * w) = a / c * w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«div_mul_div_mul_cancel_of_ne_zero» := P2M_GroundTheory_Heights__Heights_NumbersDVR_div_mul_div_mul_cancel_of_ne_zero_ccecdd92a8a4
