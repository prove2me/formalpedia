-- Prove2me | Theorems.hex_e5.hex_bf.Thm_GlobalTheory_EisMReal_pet_smul_right
-- name    : GlobalTheory.EisMReal.pet_smul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:41:12.725273+00:00
-- url     : https://prove2.me/theorems/e5bf5a1c-e7a4-572b-80ba-21454ecddf5f
-- title:
--   Eis MReal: pet smul right
-- statement:
--   The Eis MReal construction uses the pet smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformEigenvalueEqCharMulConj.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DepletedCuspEigenformEigenvalueEqCharMulConj.lean#L23-L29

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralHeckeTAdjointStatement
import Definitions.hex_92.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralSelfNeZeroCuspFormStatement
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGammaZeroPartitionWeightStatement
import Definitions.hex_1d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformEigenvalueEqCharMulConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisMReal

theorem GlobalTheory.EisMReal.pet_smul_right (k : ℕ) (ρ : ℍ → ℝ) (h f : ℍ → ℂ) (c : ℂ) :
    pet k ρ h (fun τ => c * f τ) = c * pet k ρ h f := by sorry
