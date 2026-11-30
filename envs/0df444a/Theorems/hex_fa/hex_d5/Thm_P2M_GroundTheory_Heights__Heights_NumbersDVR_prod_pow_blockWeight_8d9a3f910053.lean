-- Prove2me | Theorems.hex_fa.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_prod_pow_blockWeight_8d9a3f910053
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_prod_pow_blockWeight_8d9a3f910053
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:13:27.947832+00:00
-- url     : https://prove2.me/theorems/fad56155-fad1-41a8-9308-a5c7a296ffcd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR prod pow block Weight 8d9a3f910053: P2 M Ground Theory Heights  Heights Numbers DVR prod pow block Weight 8d9a3f910053
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR prod pow block Weight 8d9a3f910053 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR prod pow block Weight 8d9a3f910053 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpValuationCentre.lean#L20-L28

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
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
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {R T : Type*} [CommRing R] [CommRing T]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_prod_pow_blockWeight_8d9a3f910053 (t : K → T) (d : (Σ k, ι k) →₀ ℕ) :
    ∏ k, t k ^ (Finsupp.weight (blockWeight ι) d k) = ∏ s ∈ d.support, t s.1 ^ d s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«prod_pow_blockWeight» := P2M_GroundTheory_Heights__Heights_NumbersDVR_prod_pow_blockWeight_8d9a3f910053
