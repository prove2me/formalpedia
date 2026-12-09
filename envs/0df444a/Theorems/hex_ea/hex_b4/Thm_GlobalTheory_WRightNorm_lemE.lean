-- Prove2me | Theorems.hex_ea.hex_b4.Thm_GlobalTheory_WRightNorm_lemE
-- name    : GlobalTheory.WRightNorm.lemE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:26:51.432066+00:00
-- url     : https://prove2.me/theorems/eab40165-c70d-522e-859d-3a57fd2be06e
-- title:
--   WRight Norm: lem E
-- statement:
--   The WRight Norm construction uses the lem E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearBarLocalFunctionalScalar.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearBarLocalFunctionalScalar.lean#L42-L59

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_8d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalTranslationEquivariant
import Definitions.hex_95.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEmbeddingAtEveryPlace
import Definitions.hex_f0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCharacterFactorsThroughDetOfTwoNeZeroStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Definitions.hex_7f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruhStatement
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelHeisenbergOperatorsTranslationCharStatement
import Definitions.hex_97.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitaryStatement
import Definitions.hex_e3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationLocalityUnitaryGroupVStatement
import Definitions.hex_1d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEqStatement
import Definitions.hex_48.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplementaryAdelicSchwartzOfNonzeroLocalStatement
import Definitions.hex_56.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodingerStatement
import Definitions.hex_a5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhatStatement
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartzStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_64.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreservingStatement
import Definitions.hex_46.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodicMeasurableSchwartzBoundStatement
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqComponentTensorEqConstMulStatement
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_77.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartzStatement
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarIntertwinerExistsStatement
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarLocalFunctionalScalar
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix
open GlobalTheory GlobalTheory.WRightNorm

theorem GlobalTheory.WRightNorm.lemE : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    IsTriple B G X om om' → ∀ (v : Pl F) (h : UA σ G.W.J),
    ∀ φ φ₁ : (Fin a' × Fin (a + a') → Fv F v) → ℂ, φ ∈ GlobalTheory.WeilM.SB _ → φ₁ ∈ GlobalTheory.WeilM.SB _ →
      Acts (evFin F v) (om' (1, h)) φ φ₁ →
      ∀ μ : @MeasureTheory.Measure (Fin a' × Fin (a + a') → Fv F v) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
        ∫⁻ y, ‖φ₁ y‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ := by sorry
