-- Prove2me | Theorems.hex_f4.hex_e0.Thm_UpperTheory_Lit_Cas_temperedProduct
-- name    : UpperTheory.Lit.Cas.temperedProduct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:18:39.905134+00:00
-- url     : https://prove2.me/theorems/f4e07005-5e25-5b51-8b40-e38593819b64
-- title:
--   Cas: tempered Product
-- statement:
--   The Cas construction uses the tempered Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnTemp.lean#L22-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/GlnTemp.lean#L22-L47

import Mathlib
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnSuff
import Definitions.hex_14.hex_e1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TProdExp
import Definitions.hex_c9.hex_0a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_TCosocleUnit
import Definitions.hex_e8.hex_52.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnTCentred
import Definitions.hex_ff.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnTOrderfree
import Definitions.hex_33.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Development
import Definitions.hex_4a.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableUnitarizableStatement
import Definitions.hex_92.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedLanglandsFactorsSquareIntegrableStatement
import Definitions.hex_dc.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFreeStatement
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLanglandsOfIrreducibleAdmissibleStatement
import Definitions.hex_21.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ExistsSegmentRepresentationStatement
import Definitions.hex_21.hex_65.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnTemp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Cas

theorem UpperTheory.Lit.Cas.temperedProduct (hG : GlobalTheory.Published.GeometricLemma) (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness)
    (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (hE : GlobalTheory.Published.LanglandsExhaustionGL) (hC : GlobalTheory.Published.StandardCosocleGL) (hM : GlobalTheory.Published.LanglandsMultisegments)
    (hS : GlobalTheory.Published.EssSquareIntegrableSegments) : GlobalTheory.Published.TemperedProductOfSquareIntegrable := by sorry
