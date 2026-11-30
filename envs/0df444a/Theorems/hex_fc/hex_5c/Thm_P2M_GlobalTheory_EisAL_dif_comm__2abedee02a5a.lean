-- Prove2me | Theorems.hex_fc.hex_5c.Thm_P2M_GlobalTheory_EisAL_dif_comm__2abedee02a5a
-- name    : P2M_GlobalTheory_EisAL_dif_comm__2abedee02a5a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:06.53158+00:00
-- url     : https://prove2.me/theorems/fc5c5153-6cbd-5a38-a8a2-39adcfd2b503
-- title:
--   P2 M Global Theory Eis AL dif comm  2abedee02a5a: P2 M Global Theory Eis AL dif comm  2abedee02a5a
-- statement:
--   The P2 M Global Theory Eis AL dif comm  2abedee02a5a construction uses the P2 M Global Theory Eis AL dif comm  2abedee02a5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerEis.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerEis.lean#L25-L36

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeFunctionIsModularFormCoeffSeq
import Definitions.hex_94.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumDirectionIndep
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KillsTranslatesSumMulMeanDifferenceEq
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableRegularizedEisensteinLatticeTerm
import Definitions.hex_71.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumSlTwoSmul
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformProperties
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_13.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFormCoeffSeqDirichletTwistLevelMulSq
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RegularizedEisensteinLatticeSumDilateStatement
import Definitions.hex_84.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeFunctionDivisibleFirstSubstitutionStatement
import Definitions.hex_fb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletFourierMixedTwistMultipleStatement
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerEis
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
open GlobalTheory GlobalTheory.EisAL

theorem P2M_GlobalTheory_EisAL_dif_comm__2abedee02a5a (L L' : ℕ) (v w : ℤ × ℤ) (F : ℤ × ℤ → ℂ) :
    dif L v (dif L' w F) = dif L' w (dif L v F) := by sorry

alias «GlobalTheory».«EisAL».«dif_comm'» := P2M_GlobalTheory_EisAL_dif_comm__2abedee02a5a
