-- Prove2me | Theorems.hex_fe.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_relDim_lt_of_dim_lt_b7ac66ac6961
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_relDim_lt_of_dim_lt_b7ac66ac6961
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:42.520528+00:00
-- url     : https://prove2.me/theorems/fea86529-c0c2-4075-a17d-e7ed2db5d9c5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR rel Dim lt of dim lt b7ac66ac6961: P2 M Ground Theory Heights  Heights Numbers DVR rel Dim lt of dim lt b7ac66ac6961
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR rel Dim lt of dim lt b7ac66ac6961 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR rel Dim lt of dim lt b7ac66ac6961 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpVerticalFibre.lean#L68-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpVerticalFibre.lean#L68-L82

import Mathlib
import Definitions.hex_f2.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegree
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_24.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_WithBotLtNatCastOfAddOneLe
import Definitions.hex_ac.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleNeZeroFacts
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_dc.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDimStrictDrop
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_c3.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealCorresp
import Definitions.hex_3e.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialIdealMultiHomog
import Definitions.hex_91.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundlePullbackVanish
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_4e.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpVerticalFibre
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
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_relDim_lt_of_dim_lt_b7ac66ac6961 {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} {F : Type*}
    [Field F] (I : Ideal (MRing ι F)) (m : ℕ)
    (h : ringKrullDim (MRing ι F ⧸ I) < ((m + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    FieldNumbers.relDim I < (m : WithBot (WithTop ℤ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«relDim_lt_of_dim_lt» := P2M_GroundTheory_Heights__Heights_NumbersDVR_relDim_lt_of_dim_lt_b7ac66ac6961
