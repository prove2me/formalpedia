-- Prove2me | Theorems.hex_f0.hex_72.Thm_GlobalTheory_StdRead_reads_std
-- name    : GlobalTheory.StdRead.reads_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:39.531463+00:00
-- url     : https://prove2.me/theorems/f0720c5a-4a2d-5310-9981-f9f195032640
-- title:
--   Std Read: reads std
-- statement:
--   The Std Read construction uses the reads std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleUnitConstant.lean#L129-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleUnitConstant.lean#L129-L154

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_a3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyAt0Smul
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_bd.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumConjOfNegHermitianSpace
import Definitions.hex_89.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEigenvectorUniqueUpToUnit
import Definitions.hex_3c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomPairBigMemberTwistedTuple
import Definitions.hex_73.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairsExistEveryTupleOfCmThetaHypotheses
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
import Definitions.hex_bf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerModelComplexConjugateNegFormStatement
import Definitions.hex_61.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumStandardLatticesReadsThetaStatement
import Definitions.hex_b0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEisensteinRatioAlgebraicUnitStatement
import Definitions.hex_e2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuConductorExponentsPosProdEqModulusStatement
import Definitions.hex_61.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIndicatorReadsNormPowMulIntertwinedVacuumStatement
import Definitions.hex_a2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorReadsAsTranslateCurveTheta
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionIntegralPointCosetVectorEqStatement
import Definitions.hex_b1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralActionUnitCharacterEigenStatement
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairFirstConjEqSumCosetIndicatorsStatement
import Definitions.hex_95.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDetCharacterIntegralFramePowEqOneStatement
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralMatrixFrameCompletedStandardLatticeStatement
import Definitions.hex_49.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterFiniteIdeleValueEqStatement
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleUnitConstant
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
open GlobalTheory GlobalTheory.StdRead
variable {D : D7}

theorem GlobalTheory.StdRead.reads_std (hI : GlobalTheory.NormSum.Inp D) {δ t0 : ℂ} {Q : ℕ} (P : Pair D ⊤ δ t0 Q) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    {S T : HSp D} (hS : S.rank = P.a) (hT : T.rank = P.d) (hcc : D.host.ccK = ⊤) (hs : Setup ψ θ S T ⊤ δ 1) {v f : WO S T → ℂ}
    (hv : IsVacO ψ θ S T (fun _ => 1) (fun _ => 1) (stdL D S.rank : Set (Fin S.rank → D.host.E))
      (stdL D T.rank : Set (Fin T.rank → D.host.E)) v)
    {c : ℂ} (hc : c • P.e0 ∈ Th D (tor0 D ⊤ δ) (stdL D P.a) (stdL D P.d)) (hr : Reads ψ θ hS hT ⊤ δ 1 (c • P.e0) v)
    {e : AE D} {𝔪 : Ideal (𝓞 D.host.E)} (hm : GoodMod e 𝔪) {ν : (AE D)ˣ →* Circle} (hν : HasFinPart ν⁻¹ P.W.chV' P.W.ep')
    (hk : KillsCong ν 𝔪) {β : GL (Fin S.rank) (EAf D)} (hβ : Formalism.L2.DIV.IsFrame β (stdL D S.rank))
    (hstd : GlobalTheory.FunObj.SqNum.IsStdDatum P 𝔪 0) {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) e (latO S T (stdL D S.rank : Set (Fin S.rank → D.host.E))
      (stdL D T.rank : Set (Fin T.rank → D.host.E)) fun _ => True) 1 v Tm)
    (hf : f = Tm fun w => starRingEnd ℂ (stdFst ν e 𝔪 S T β 1 w)) :
    ∃ u, IsPh u ∧ Reads ψ θ hS hT ⊤ δ 1 ((c * u) • P.F) f := by sorry
