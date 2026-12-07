-- Prove2me | Theorems.hex_e9.hex_3a.Thm_P2M_GlobalTheory_ThKMixXEx_extend_zero__m_9eebe7fc4f00
-- name    : P2M_GlobalTheory_ThKMixXEx_extend_zero__m_9eebe7fc4f00
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:51:14.459491+00:00
-- url     : https://prove2.me/theorems/e93a16bb-aa3a-5147-b1c8-aaeb0d2f1c9e
-- title:
--   P2 M Global Theory Th KMix XEx extend zero  m 9eebe7fc4f00: P2 M Global Theory Th KMix XEx extend zero  m 9eebe7fc4f00
-- statement:
--   The P2 M Global Theory Th KMix XEx extend zero  m 9eebe7fc4f00 construction uses the P2 M Global Theory Th KMix XEx extend zero  m 9eebe7fc4f00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/AdaptedPlanePairRestriction.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/MixedModelPlanes/AdaptedPlanePairRestriction.lean#L29-L35

import Mathlib
import Definitions.hex_2d.hex_e5.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_Imports
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_0b.hex_73.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExistsAdaptedBasisHermitian
import Definitions.hex_16.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_DarbouxCoordinatesGoodModel
import Definitions.hex_d4.hex_85.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedBasisHermitianUnique
import Definitions.hex_c0.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExistsRestrictionExtendByZero
import Definitions.hex_75.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExtendByZeroMemSchA
import Definitions.hex_d2.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_ExtendByZeroSchwartzBruhatMap
import Definitions.hex_05.hex_23.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_MixedModelPlanes_AdaptedPlanePairRestriction
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThKMixXEx

theorem P2M_GlobalTheory_ThKMixXEx_extend_zero__m_9eebe7fc4f00 {α β M : Type} {j : α → β} (hj : Function.Injective j) [Zero M] :
    Function.extend j (0 : α → M) 0 = 0 := by sorry

alias «GlobalTheory».«ThKMixXEx».«extend_zero'_m» := P2M_GlobalTheory_ThKMixXEx_extend_zero__m_9eebe7fc4f00
