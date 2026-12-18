-- Prove2me | Theorems.hex_de.hex_19.Thm_GlobalTheory_GSep_IntTerm_isUnit_of_sub_mem
-- name    : GlobalTheory.GSep.IntTerm.isUnit_of_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T03:00:30.680865+00:00
-- url     : https://prove2.me/theorems/de19077d-31c5-5dfa-9a31-62a2ed49a860
-- title:
--   Int Term: is Unit of sub mem
-- statement:
--   The Int Term construction uses the is Unit of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberExistsIntegralTermsUnitShift.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberExistsIntegralTermsUnitShift.lean#L42-L45

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
import Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDividingLabelsIffClassZeroStatement
import Definitions.hex_89.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsFramesThetaSectionMemberStatement
import Definitions.hex_59.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTorsionPointMemberHasLabelStatement
import Definitions.hex_76.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIsUnitDividingThetaConstantNeZeroDvdStatement
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalTorsionPointLiftSectionTorusExtensionStatement
import Definitions.hex_71.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointEqAdicSumTermsStatement
import Definitions.hex_b8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionFrameEqConstMulIntegralGeneratorStatement
import Definitions.hex_b6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneTermEqConstMulPsiMulThetaStatement
import Definitions.hex_bf.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTranslateThetaSectionUnitStatement
import Definitions.hex_dc.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSectionsExhaustOfGenericGeometricStatement
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricTorsionPointAbelianPartLiesUnderClassZeStatement
import Definitions.hex_16.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicSumFractionFieldEqMulIntegralCongrStatement
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsIntegralTermsUnitShift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.IntTerm
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.IntTerm

theorem GlobalTheory.GSep.IntTerm.isUnit_of_sub_mem {V : Type} [CommRing V] [IsLocalRing V] {a b : V} (h : a - b ∈ maximalIdeal V) :
    IsUnit a ↔ IsUnit b := by sorry
