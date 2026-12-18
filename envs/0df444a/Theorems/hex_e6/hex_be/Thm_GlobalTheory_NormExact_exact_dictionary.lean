-- Prove2me | Theorems.hex_e6.hex_be.Thm_GlobalTheory_NormExact_exact_dictionary
-- name    : GlobalTheory.NormExact.exact_dictionary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:15:39.90243+00:00
-- url     : https://prove2.me/theorems/e6be6941-69c3-5e7d-8427-54c3ef25d529
-- title:
--   Norm Exact: exact dictionary
-- statement:
--   The Norm Exact construction uses the exact dictionary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCongLevelOfIsBlockLevel.lean#L388-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCongLevelOfIsBlockLevel.lean#L388-L399

import Mathlib
import Definitions.hex_1e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPeriodSq
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorIsThetaFunctionDefinitePairStatement
import Definitions.hex_3e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRealFixesFockMaximalMinorsStatement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsMixMaximalMinorFockVectorsUnitaryStatement
import Definitions.hex_73.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemL2OfContinuousAutomorphicStatement
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDefiniteUnitaryQuotientEqClassSumStatement
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_ce.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqZeroOfReal
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_57.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStandardPositiveDefiniteHermitianSpaceRankStatement
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicEmbeddingStandardUnitaryGroupStatement
import Definitions.hex_58.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactLevelOfStandardCongruenceLevelStatement
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVolumeOneMeasureDefiniteOpenCompactStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMeasureEqRelIndexSmulStatement
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormScaleCurveIdealStatement
import Definitions.hex_7c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfThetaModelCharacterStatement
import Definitions.hex_dc.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasInfinityExponentOfFinitePartPowerStatement
import Definitions.hex_9d.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicThetaReadsCurveThetaFunctionStatement
import Definitions.hex_7c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockVacuumOfReadsGaussianEntireStatement
import Definitions.hex_8a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslationStatement
import Definitions.hex_4a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorMinorProductOriginEqPeriodsJetStatement
import Definitions.hex_e4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedThetaFunctionsReadOfMovedVacuumReadsStatement
import Definitions.hex_7d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFinitePartMovesVacuumAsThetaModelStatement
import Definitions.hex_77.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCongLevelOfIsBlockLevel
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_ae.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_coord
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_AdTh_SerOf_norm
import Theorems.hex_6f.hex_49.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTwistColumns_TwistFactorAt_norm
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 Hf lamOf area Th U)
open Formalism.MainNotions.StandardLatticesGL3 (WeilO HeckeU TT stdL pt oddE0)
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict GlobalTheory.NormExact
open GlobalTheory.BotFormula (IsFinPt)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassFunctionSumIntegral (IsDefiniteSpace IsOpenCompactLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.NormExact
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} {P : Pair D cc δ t0 Q} {X : Data P} {r : D.host.E}

theorem GlobalTheory.NormExact.exact_dictionary (P : Pair D cc δ t0 Q) (hI : GlobalTheory.NormSum.Inp D) (hJ : IsCongLevel P.J) :
    0 < normConst D cc δ P.a P.n ∧
    (∃ (X : Data P) (r : D.host.E) (K₀ : Subgroup (GL (Fin X.B.rank) (Lev.EAf D))) (μ₀ : Measure (GA D X.B)),
      IsExact P X r ∧ IsMaxLevel X.toFrame K₀ μ₀) ∧
    ∀ (X : Data P) (r : D.host.E) (K₀ : Subgroup (GL (Fin X.B.rank) (Lev.EAf D))) (μ₀ : Measure (GA D X.B)),
      IsExact P X r → IsMaxLevel X.toFrame K₀ μ₀ →
      IsDictWt P X ∧ (∀ T, GlobalTheory.Core.Rk.IP.UpConv X.om X.m μ₀ (X.fock T) 1) ∧
      (∀ h T, X.lift T (X.ιB h) = X.c₁ * P.coord h T) ∧ ‖X.c₁‖ ^ 2 * normConst D cc δ P.a P.n = 1 ∧
      (P.norm : ℂ) = (normConst D cc δ P.a P.n : ℂ) * (P.J.relIndex (intG D P.d) : ℂ) *
        ∑ T, GlobalTheory.Cusp.petersson X.B μ₀ (X.lift T) (X.lift T) := by sorry
