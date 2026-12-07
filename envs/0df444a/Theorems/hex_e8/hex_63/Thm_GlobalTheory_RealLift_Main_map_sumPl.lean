-- Prove2me | Theorems.hex_e8.hex_63.Thm_GlobalTheory_RealLift_Main_map_sumPl
-- name    : GlobalTheory.RealLift.Main.map_sumPl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:10:25.193489+00:00
-- url     : https://prove2.me/theorems/e863998c-552d-507b-b740-a8d64b46bc86
-- title:
--   Main: map sum Pl
-- statement:
--   The Main construction uses the map sum Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelReal.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelReal.lean#L75-L79

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityOneStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExistsStatement
import Definitions.hex_6b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBoundsStatement
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNontrivialLiftModuleStatement
import Definitions.hex_96.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointShapeGeneratedStatement
import Definitions.hex_b2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeightStatement
import Definitions.hex_5e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRootStatement
import Definitions.hex_f3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRootNegStatement
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeForcedLambdaStatement
import Definitions.hex_3c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotientStatement
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_5f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyFinitePiTensorSumOfFactorOperatorsStatement
import Definitions.hex_88.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectorsStatement
import Definitions.hex_9e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatibleStatement
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_fb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLinesStatement
import Definitions.hex_a5.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLinesStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_23.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSecondOfPrintsStatement
import Definitions.hex_85.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecondStatement
import Definitions.hex_88.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExistsStatement
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtAlgebraMapSgnAdSubOneStatement
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

theorem GlobalTheory.RealLift.Main.map_sumPl (p : ∀ i, V i →ₗ[ℂ] W i) (L : ∀ i, Module.End ℂ (V i)) (L' : ∀ i, Module.End ℂ (W i))
    (h : ∀ i, p i ∘ₗ L i = L' i ∘ₗ p i) : PiTensorProduct.map p ∘ₗ sumPl L = sumPl L' ∘ₗ PiTensorProduct.map p := by sorry
