-- Prove2me | Theorems.hex_dc.hex_cc.Thm_GlobalTheory_CharLiftStep_cycAt_or_split
-- name    : GlobalTheory.CharLiftStep.cycAt_or_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T12:47:52.662178+00:00
-- url     : https://prove2.me/theorems/dccc26fa-1465-5e66-94f5-e32e924abd59
-- title:
--   Char Lift Step: cyc At or split
-- statement:
--   The Char Lift Step construction uses the cyc At or split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BijectiveOfSplit.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BijectiveOfSplit.lean#L29-L48

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_6a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationTowerCompatible
import Definitions.hex_ce.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientComp
import Definitions.hex_d4.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepSatakeParametersUniqueStatement
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PolarizedPairSatakeParameterConjugatePlace
import Definitions.hex_39.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_PolOfSatOfThetaSat
import Definitions.hex_89.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ThetaSatakeParametersInverse
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_4f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharNormDescentStatement
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedAtValueHeckeCharCompIdeleNormStatement
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnderConjugatePlaceEqConjugatePlaceUnderStatement
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EventuallyCofiniteUnderOfEventuallyCofinitePlaceStatement
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormVEqNormVUnderPowStatement
import Definitions.hex_fa.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfSplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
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
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CharLiftStep
open Matrix
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem GlobalTheory.CharLiftStep.cycAt_or_split [IsGalois K M] (hp : (Module.finrank K M).Prime) (v : HeightOneSpectrum (𝓞 K))
    (u : HeightOneSpectrum (𝓞 M)) [u.asIdeal.LiesOver v.asIdeal] :
    GlobalTheory.FunExt.CycAt v u ∨ (u.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ u.asIdeal.inertiaDeg (𝓞 K) = 1) := by sorry
