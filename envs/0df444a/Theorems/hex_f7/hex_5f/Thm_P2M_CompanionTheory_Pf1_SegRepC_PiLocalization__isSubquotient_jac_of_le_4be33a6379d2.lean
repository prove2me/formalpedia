-- Prove2me | Theorems.hex_f7.hex_5f.Thm_P2M_CompanionTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_4be33a6379d2
-- name    : P2M_CompanionTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_4be33a6379d2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:43:10.996627+00:00
-- url     : https://prove2.me/theorems/f75f4800-4067-5d2c-9407-60ad2766b265
-- title:
--   P2 M Companion Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 4be33a6379d2: P2 M Companion Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 4be33a6379d2
-- statement:
--   The P2 M Companion Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 4be33a6379d2 construction uses the P2 M Companion Theory Pf1 Seg Rep C Pi Localization  is Subquotient jac of le 4be33a6379d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/IsSubquotientJacOfLe.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/SegmentSubquotients/IsSubquotientJacOfLe.lean#L37-L44

import Mathlib
import Definitions.hex_cf.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegTwo
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_b2.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivOfMultiplicityOneUniqueFactor
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_d4.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetQuotientEigenvector
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_02.hex_35.Def_CompanionTheory_AutomorphicTheory_SegmentRepresentations_IrreducibleSegments_IsIrreduciblePiTensorSegTerm
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_02.hex_72.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_IsSubquotientJacOfLe
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory CompanionTheory.Pf1 CompanionTheory.Pf1.SegRepC CompanionTheory.Pf1.SegRepC.PiLocalization₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option synthInstance.maxHeartbeats 400000

theorem P2M_CompanionTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_4be33a6379d2 {d l : ℕ} (σ : IrrRep (GL (Fin d) k))
    {S T : Subrepresentation (multiProd (consecBlocks l d) (segTerm σ.ρ l))} (hST : S.toSubmodule ≤ T.toSubmodule)
    {X : Type} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ (Levi k fun _ : Fin l => Fin d) X}
    (h : IsSubquotient π (jac (consecBlocks l d) S.toRepresentation)) :
    IsSubquotient π (jac (consecBlocks l d) T.toRepresentation) := by sorry

alias «CompanionTheory».«Pf1».«SegRepC».«PiLocalization₂».«isSubquotient_jac_of_le» := P2M_CompanionTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_4be33a6379d2
