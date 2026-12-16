-- Prove2me | Theorems.hex_ff.hex_be.Thm_GlobalTheory_SepPer_PerNe_multT_apply_mul_lev
-- name    : GlobalTheory.SepPer.PerNe.multT_apply_mul_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:37:45.431096+00:00
-- url     : https://prove2.me/theorems/ffbee0db-60aa-5a1f-bfa9-f6bf0146f1ff
-- title:
--   Per Ne: mult T apply mul lev
-- statement:
--   The Per Ne construction uses the mult T apply mul lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCuspFormPeriodNeZero.lean#L34-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCuspFormPeriodNeZero.lean#L34-L57

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_01.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentPeriodAdelicClausesOfRealStatement
import Definitions.hex_60.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCuspFormLeOfShortLineStatement
import Definitions.hex_4d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesIdentityTermDominatesStatement
import Definitions.hex_b8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesMultiplicity
import Definitions.hex_4c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientDecayKFiniteSecondVectorStatement
import Definitions.hex_97.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRowGridBottomSelfDualLatticesStatement
import Definitions.hex_c8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentPeriodValueLipschitzRealOneParameterStatement
import Definitions.hex_a6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultTApplyRapidDec
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TprodEqZeroOfKFinOff
import Definitions.hex_5f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealTranslationCuspFormMapsEqSmoothLinearMap
import Definitions.hex_98.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultRealElt
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SurjectiveTopMap
import Definitions.hex_7e.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientPoincareSeriesMoveRealPointStatement
import Definitions.hex_22.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBoundMultiplicityValueExceedsHalfStatement
import Definitions.hex_50.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsContAutRTrans
import Definitions.hex_ed.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCuspFormPeriodNeZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.PerNe

theorem GlobalTheory.SepPer.PerNe.multT_apply_mul_lev {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S}
    {J : Set (GA D V)} {χ : GA D V → ℂ} {F : SmT M →ₗ[ℂ] (GA D V → ℂ)} (hF : F ∈ MultT θ M J χ) (v : SmT M) :
    ∀ k ∈ J, ∀ g, F v (g * k) = χ k * F v g := by sorry
