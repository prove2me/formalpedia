-- Prove2me | Theorems.hex_f9.hex_9c.Thm_GlobalTheory_PlaceRead_span_translate
-- name    : GlobalTheory.PlaceRead.span_translate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T18:17:52.466791+00:00
-- url     : https://prove2.me/theorems/f99c78eb-3b04-5e81-93ea-458a2c79c016
-- title:
--   Place Read: span translate
-- statement:
--   The Place Read construction uses the span translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChoiceSideTwistedConsistent.lean#L208-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ChoiceSideTwistedConsistent.lean#L208-L246

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_be.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChoiceSideWithE
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_54.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AuxiliaryPrimeNeTypePrime
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_9b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDefiniteSpacesStandardAndLarge
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceIndexMemFirstPairOfCompatibleChoice
import Definitions.hex_93.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLatticeTwistedTupleSpanTopStatement
import Definitions.hex_a2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentComplexOfSubfieldCoeffLatticeStatement
import Definitions.hex_15.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientLatticeEqSmallCoefficientFieldStatement
import Definitions.hex_da.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenFieldFormsProportionalOfReadings
import Definitions.hex_2c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumsTwistedDefiniteFormsRationalStatement
import Definitions.hex_16.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteComplexFormsEqTwistComplexFormsFockModel
import Definitions.hex_09.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelTwistCharacterMemCoefficientIntegersStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftFormAtEvaluationVectorEqRealisationLiftStatement
import Definitions.hex_7c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftTwistLevelFormEqUnitMulClassSumStatement
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFormsCentralTranslateIffStatement
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugationScaledCoordsIntegralFormsTwistStatement
import Definitions.hex_3d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingCompatAtPlaceStatement
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateFunctionAtPlaceStatement
import Definitions.hex_b7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixBaseOfFixingFieldStatement
import Definitions.hex_3b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsScaleTwistedPlaceCoefficientMapStatement
import Definitions.hex_b1.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumsConjugateTwistsConjugateExpansionsStatement
import Definitions.hex_10.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistViaEmbeddingGoodConjugateStatement
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitPrimeProductOfTwistedPlaceTupleStatement
import Definitions.hex_dd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExtensionComplexDataEmbeddingRestrictCoeffStatement
import Definitions.hex_35.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralUnitOfIsUnitAwayFromLevelEmbeddingStatement
import Definitions.hex_28.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalRowSeriesStatement
import Definitions.hex_76.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingOkClassAtPlaceStatement
import Definitions.hex_ef.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesCharacterInverseStatement
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralFormsEqSpanDedekindCoefRingStatement
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLatticeFockPolysSpanIntegralForms
import Definitions.hex_2d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DefiniteFormReadingInjectiveLatticeIntegralFormsStatement
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChoiceSideTwistedConsistent
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_0a.hex_59.Thm_GlobalTheory_LevelPlaces_places
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_aa.hex_9d.Thm_GlobalTheory_PlaceRead_used_of_tw
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.HeightCounting.Up (PrN)
open GlobalTheory GlobalTheory.PlaceRead
variable {D : D7} {X : RealSide D} {X0 : BaseLevelRowSide D} {Y : GlobalTheory.Mem.R3.Read (A3 := X.A3) X.R.toRealDat X.F.lv2 X0} {S : NX.RatDat D.ntw}
  {YS : NX.NExpRealS X.R X.cG S} {Z : ExportTie YS X.geo.v₀} {c : NChoice D} {w : D.what₂.places.Pl} {j : Fin D.R.m}

theorem GlobalTheory.PlaceRead.span_translate (H : AtPlace Y Z c w j) {ι : KE c w →+* ℂ} (hι : ∀ x, ι (c.embW w x) = D.what₂.embLL x)
    {u : ∀ τ, lowT (X.R.MW j (sg0 D X.A3.A)) τ} (hu : IsLow X j u) {κ : ℂ} (hκ : κ ≠ 0) (hs : IsScale X.R X.geo.v₀ (baseOf Z c w j) κ)
    {z : GA D (Vc D j)} (hz : IsCentAt j (X.R.Q (Y.tupT (D.what₂.muTw w))) z) :
    ((baseOf Z c w j).mtLat (embLL0 D) (labLL0 D) (ringOf ι) (twVia Z.ρ ι) : Set (Amb D j)) =
      Submodule.span (ringOf ι) ((fun x h => (κ⁻¹ • fockOf Y (used_of_tw H.tw) j u (D.what₂.jMt (D.what₂.muTw w) (j.1 + 1) x))
        (h * finPt (Vc D j) z)) '' latS w (j.1 + 1)) := by sorry
