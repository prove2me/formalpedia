-- Prove2me | Theorems.hex_e2.hex_51.Thm_GlobalTheory_SnFam_Gen_stepFamG_of_fam
-- name    : GlobalTheory.SnFam.Gen.stepFamG_of_fam
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:59:20.539835+00:00
-- url     : https://prove2.me/theorems/e251c75a-8b9a-5935-9f10-e0c1abca0f45
-- title:
--   Gen: step Fam G of fam
-- statement:
--   The Gen construction uses the step Fam G of fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericRowFamilyStepOfLeaves.lean#L34-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GenericRowFamilyStepOfLeaves.lean#L34-L69

import Mathlib
import Definitions.hex_ea.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqFam
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericRowFamilyStepOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
  Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.MainEqFam Formalism.MainNotions.S.LocNG GlobalTheory.SnFam
open GlobalTheory GlobalTheory.SnFam GlobalTheory.SnFam.Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SnFam.Gen.stepFamG_of_fam : (∀ D : D7, 4 * D.R.rS + 7 ≤ D.R.k → Formalism.L2.SG.FamDefs.LocalLowerBoundAllCosets D.R.k D.R.rS 9) →
    Formalism.L2.SG.FamDefs.HTie → FamGen → FamilyWeightSumUnfoldingIdentity → WeightsFam → FamilyGroupSumFactorsWeightAmplitude → ExistFam →
    Formalism.L2.SG.Pf.MainEqFam.StepFamG := by sorry
