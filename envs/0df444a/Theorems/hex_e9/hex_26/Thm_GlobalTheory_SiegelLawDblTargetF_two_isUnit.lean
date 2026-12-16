-- Prove2me | Theorems.hex_e9.hex_26.Thm_GlobalTheory_SiegelLawDblTargetF_two_isUnit
-- name    : GlobalTheory.SiegelLawDblTargetF.two_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:45:45.798501+00:00
-- url     : https://prove2.me/theorems/e926306b-b736-5f1c-a7e9-fb8fee7cf995
-- title:
--   Siegel Law Dbl Target F: two is Unit
-- statement:
--   The Siegel Law Dbl Target F construction uses the two is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilSectionLawDiagonalLagrangian.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelWeilSectionLawDiagonalLagrangian.lean#L37-L40

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenber
import Definitions.hex_d6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationValueAtOriginLeviFactor
import Definitions.hex_24.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicGLCircleCharacterTrivialOnDetOne
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalLagrangianIntegralSiegelParabolicTransfo
import Definitions.hex_7e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceSiegelLawDiagonalLagrangianCharacter
import Definitions.hex_ab.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharEqOneOfTrivialOverSplitPlacesCmStatement
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAdelesStableRangeOneStatement
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilSectionLawDiagonalLagrangian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.SiegelLawDblTargetF

theorem GlobalTheory.SiegelLawDblTargetF.two_isUnit (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    IsUnit (2 : AF F ⊗[F] E) := by sorry
