-- Prove2me | Theorems.hex_f3.hex_cd.Thm_P2M_GlobalTheory_EisM_slz_smul__352eb8671d6c
-- name    : P2M_GlobalTheory_EisM_slz_smul__352eb8671d6c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:42.425871+00:00
-- url     : https://prove2.me/theorems/f3cdeb44-1b5c-5eb6-8a66-69a3069de04a
-- title:
--   P2 M Global Theory Eis M slz smul  352eb8671d6c: P2 M Global Theory Eis M slz smul  352eb8671d6c
-- statement:
--   The P2 M Global Theory Eis M slz smul  352eb8671d6c construction uses the P2 M Global Theory Eis M slz smul  352eb8671d6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigenfunctionalAllCharactersOfAtkinLehner.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigenfunctionalAllCharactersOfAtkinLehner.lean#L31-L32

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_2c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeTOfPrimeNotDvdStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_5c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperatorsStatement
import Definitions.hex_50.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerSlashIsModularFormCoeffSeqStatement
import Definitions.hex_9b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LamExtendByZeroStatement
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearFunctionalEqCoeffLinearCombinationFinite
import Definitions.hex_5f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionFunctionInjectiveOfPolynomialGrowth
import Definitions.hex_2e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructure
import Definitions.hex_5c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSturmBoundIsModularFormCoeffSeq
import Definitions.hex_9a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenfunctionalAllCharactersOfAtkinLehner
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
open GlobalTheory GlobalTheory.EisM

theorem P2M_GlobalTheory_EisM_slz_smul__352eb8671d6c (k : ℕ) (δ : M2) (z : ℂ) (f : ℍ → ℂ) : slz k δ (z • f) = z • slz k δ f := by sorry

alias «GlobalTheory».«EisM».«slz_smul'» := P2M_GlobalTheory_EisM_slz_smul__352eb8671d6c
