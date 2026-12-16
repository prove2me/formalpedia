-- Prove2me | Theorems.hex_f6.hex_94.Thm_GlobalTheory_BaseCmp_exists_move
-- name    : GlobalTheory.BaseCmp.exists_move
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:27:47.892912+00:00
-- url     : https://prove2.me/theorems/f694292d-b935-5581-b0e4-f9f43dabac6b
-- title:
--   Base Cmp: exists move
-- statement:
--   The Base Cmp construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseUpperBound.lean#L203-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseUpperBound.lean#L203-L217

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralUniformiserActsByDilationTameKernelStatement
import Definitions.hex_29.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameKernelVectorUnitMulDilatedFlatStatement
import Definitions.hex_e0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatThetaQuotientAtPrincipalLevelProofStatement
import Definitions.hex_a3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTraceLevelCompatibleProofStatement
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefLatticeIndepCoefMapProofStatement
import Definitions.hex_fd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeBaseChangeSpanProofStatement
import Definitions.hex_86.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterFiniteOrderDefiniteFormsStatement
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsCentAtScalar
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealizationEmbeddingCompatible
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_0d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefScale
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_72.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctions
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeLowerBlockVectorMultipleKernelTranslate
import Definitions.hex_62.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodFormsSpannedByThetaSeriesOfClassSums
import Definitions.hex_8d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLatAtIffHat
import Definitions.hex_40.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientMapUniqueBijectiveComplexExtension
import Definitions.hex_51.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentRowsMap
import Definitions.hex_fe.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsKsFormOfAlgebraicFormsIso
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodBaseDataWeightEqLiftCoeffModuleWeight
import Definitions.hex_57.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ForcedContentEqScaleAtResidueChar
import Definitions.hex_ce.hex_07.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_KerDiag
import Definitions.hex_4d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafTW1OfAllConjugatesGood
import Definitions.hex_6f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleThetaKernelTameCharacter
import Definitions.hex_fe.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelThetaSeriesSpanOverClassRepresentatives
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_d0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseUpperBound
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_0a.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqGlue_theta
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_AbPartSym_exists_move
import Theorems.hex_00.hex_46.Thm_GlobalTheory_Chain_LiftReg_Tame_theta
import Theorems.hex_b1.hex_e1.Thm_GlobalTheory_ChartBaseChange_exists_move
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_Dict_Setup_exists_move
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_Ex_AbPartCube_exists_move
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_FamIntAt_exists_move
import Theorems.hex_fe.hex_6b.Thm_GlobalTheory_FieldBaseChange_exists_move
import Theorems.hex_8e.hex_28.Thm_GlobalTheory_FlatVecSum_princ_good
import Theorems.hex_3a.hex_c3.Thm_GlobalTheory_FrameLift_exists_move
import Theorems.hex_28.hex_24.Thm_GlobalTheory_FrameMove_exists_move
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_04.hex_70.Thm_GlobalTheory_LevelActionLaws_exists_move
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_OneMapRef_Frames_exists_move
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_79.hex_fc.Thm_GlobalTheory_PartsOccurProof_exists_move
import Theorems.hex_03.hex_22.Thm_GlobalTheory_PrimeUnif_exists_move
import Theorems.hex_08.hex_5a.Thm_GlobalTheory_RigidGeneric_exists_move
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_SS_FinUnion_exists_move
import Theorems.hex_25.hex_fa.Thm_GlobalTheory_TorsFrameInt_exists_move
import Theorems.hex_4a.hex_dd.Thm_GlobalTheory_UnitaryCharacter_exists_move
import Theorems.hex_2b.hex_a4.Thm_GlobalTheory_ZJ_TestNorm_IsLift_theta
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
open Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.ConjTwist GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.OnTies GlobalTheory.OnCmp
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BaseCmp
open GlobalTheory.FlatVecSum (princ princ_good)
variable {D : D7} {ρ : Setup D.ntw} (hρ : ρ.Good) (i : D.ntw.Tw) (j : Fin D.R.m) (b : Bool)
include hρ

theorem GlobalTheory.BaseCmp.exists_move {h : GA D (Vc D j)} (hh : h ∈ GfC (Vc D j)) :
    ∃ (s : Finset (Pl D.host.E)) (h' : GA D (Vc D j)) (T : PolF D (Wc D j).rank (Vc D j).rank →ₗ[ℂ] PolF D (Wc D j).rank (Vc D j).rank)
      (ζ : ℂ), (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ (∀ P, ρ.theta i j b h P = ζ • ρ.theta i j b h' (T P)) ∧
      ∀ P ∈ ρ.lat i j b (ρ.eO i b).range h, ρ.IsDatum i j b s h' (T P) := by sorry
