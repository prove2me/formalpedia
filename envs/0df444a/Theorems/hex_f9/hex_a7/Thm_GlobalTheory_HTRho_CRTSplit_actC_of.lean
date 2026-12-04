-- Prove2me | Theorems.hex_f9.hex_a7.Thm_GlobalTheory_HTRho_CRTSplit_actC_of
-- name    : GlobalTheory.HTRho.CRTSplit.actC_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:23.28837+00:00
-- url     : https://prove2.me/theorems/f9a78aa9-3e4b-5fd6-859a-5dc12cc33e0c
-- title:
--   CRTSplit: act C of
-- statement:
--   The CRTSplit construction uses the act C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceQuotientActionTop.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAugmentationSubspaceQuotientActionTop.lean#L27-L29

import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_10.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAugmentationSubspaceQuotientActionTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module GlobalTheory.HTRho GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
noncomputable section
open GlobalTheory GlobalTheory.HTRho GlobalTheory.HTRho.CRTSplit
variable {k O C V : Type*} [Field k] [Ring O] [CommRing C] [Algebra C O] [AddCommGroup V] [Module k V]

theorem GlobalTheory.HTRho.CRTSplit.actC_of (τ : O →+* Module.End k V) (c : C) :
    actC τ (MonoidAlgebra.of k C c) = τ (algebraMap C O c) := by sorry
