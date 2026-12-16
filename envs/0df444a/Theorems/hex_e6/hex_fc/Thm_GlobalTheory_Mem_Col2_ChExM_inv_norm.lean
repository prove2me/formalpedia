-- Prove2me | Theorems.hex_e6.hex_fc.Thm_GlobalTheory_Mem_Col2_ChExM_inv_norm
-- name    : GlobalTheory.Mem.Col2.ChExM.inv_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:54:03.310427+00:00
-- url     : https://prove2.me/theorems/e6fc3dda-9292-5b08-a998-10e58cc6822b
-- title:
--   Ch Ex M: inv norm
-- statement:
--   The Ch Ex M construction uses the inv norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteOrderChartsMiddleSteps.lean#L268-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteOrderChartsMiddleSteps.lean#L268-L291

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitaryStatement
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLocalLevelFirstFactorReadsComponentStatement
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_93.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLevelCharacterFiniteOrderStatement
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenLevelCutByCosetStabiliserStatement
import Definitions.hex_ea.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugatedChartDataLocalLevelAtQStatement
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExactOfIsAdelicPointOfFramedLatticeStatement
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelIffFramesOnPointsStatement
import Definitions.hex_71.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCharacterFramesOnPointsStatement
import Definitions.hex_77.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartClassesBijectiveOrbitsFramedLatticesStatement
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartClassStabiliserRationalPartsStatement
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetMovesWithFrameChangeStatement
import Definitions.hex_ad.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepPointDeterminedByLatticeInvariantsStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetsInFramesEqIffReductionsStatement
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepPointGivenReductionsCosetsStatement
import Definitions.hex_f3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetTwistPrimeEmptyOrCosetStatement
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelAtTwistPrimesIsOpenStatement
import Definitions.hex_81.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotUnderTwistPrimeStatement
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChExM
open GlobalTheory.Mem.Col2.ChEx
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)

theorem GlobalTheory.Mem.Col2.ChExM.inv_norm (hI : I.Ok) (hPr : (B.primes X).Ok) (u : B.Word) (a : I.ι) (i : ℕ) (b : (I.stp u a i).β)
    (q q' : PtAt B.R I.sel (I.tup a) (I.cst a) u i) (h : bar q = bar q') (h' : cqOf q = cqOf q') :
    bar (rpT I u a i ((I.stp u a i).cl b q)) = bar (rpT I u a i ((I.stp u a i).cl b q')) ∧
    cqOf (rpT I u a i ((I.stp u a i).cl b q)) = cqOf (rpT I u a i ((I.stp u a i).cl b q')) := by sorry
