-- Prove2me | Theorems.hex_f1.hex_0e.Thm_P2M_GlobalTheory_ThetaFibreScalar_fam_B_zero_73b0f196ae49
-- name    : P2M_GlobalTheory_ThetaFibreScalar_fam_B_zero_73b0f196ae49
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:32:21.926067+00:00
-- url     : https://prove2.me/theorems/f10e9eda-16f9-5e39-8841-2d336b95b44a
-- title:
--   P2 M Global Theory Theta Fibre Scalar fam B zero 73b0f196ae49: P2 M Global Theory Theta Fibre Scalar fam B zero 73b0f196ae49
-- statement:
--   The P2 M Global Theory Theta Fibre Scalar fam B zero 73b0f196ae49 construction uses the P2 M Global Theory Theta Fibre Scalar fam B zero 73b0f196ae49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFibreSectionEqScalarMulIntegralTheta.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFibreSectionEqScalarMulIntegralTheta.lean#L24-L33

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecNeZero
import Definitions.hex_b2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorDataFactorInclusionProjectionProps
import Definitions.hex_1b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFibreSectionEqScalarMulIntegralTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.FieldBaseChange GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.ThetaFibreScalar

theorem P2M_GlobalTheory_ThetaFibreScalar_fam_B_zero_73b0f196ae49 {V₁ : Type} [CommRing V₁] [IsDomain V₁] (D : DegPre V₁) :
    D.famφB 0 = ![𝟙 _, 𝟙 _, (toUnit D.P.A ≫ η[D.P.A]).left, (toUnit D.P.A ≫ η[D.P.A]).left] := by sorry

alias «GlobalTheory».«ThetaFibreScalar».«famφB_zero» := P2M_GlobalTheory_ThetaFibreScalar_fam_B_zero_73b0f196ae49
