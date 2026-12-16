-- Prove2me | Theorems.hex_e6.hex_d6.Thm_GlobalTheory_MBLow_Cl_GeoOne_eu_gen
-- name    : GlobalTheory.MBLow.Cl.GeoOne.eu_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:20:14.769225+00:00
-- url     : https://prove2.me/theorems/e6d647a3-0229-5ebe-8f58-5d0d6b2f9179
-- title:
--   Geo One: eu gen
-- statement:
--   The Geo One construction uses the eu gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassicalAbelianPartValuesOfNormalForm.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClassicalAbelianPartValuesOfNormalForm.lean#L93-L96

import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEntireMulEqZero
import Definitions.hex_d9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TangentVectorExistsUniqueUniformisingVector
import Definitions.hex_9e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValIsoChart
import Definitions.hex_ca.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValIso
import Definitions.hex_48.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TorusExtensionOverCompleteLocalDvr
import Definitions.hex_1e.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolJetC
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointOverOriginLiftsTangentVectorUniformisedStatement
import Definitions.hex_a4.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicUniformizationComplexBaseChangeStatement
import Definitions.hex_a5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFunctionValuesClassicalUniformisationStatement
import Definitions.hex_14.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedFibreFrameAtOriginEqRigidificationStatement
import Definitions.hex_49.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClassicalAbelianPartValuesOfNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.MBLow GlobalTheory.MBLow.Cl GlobalTheory.MBLow.Cl.GeoOne
open GlobalTheory.CubeValues GlobalTheory.SymmetricSemicharacter GlobalTheory.EigenNorm GlobalTheory.FrameValue

theorem GlobalTheory.MBLow.Cl.GeoOne.eu_gen (x : KeyIn ℂ) (g : ℕ) (hg : x.P.g = g) (u : HolUnif x.P.A x.P.L g) :
    ∀ w, IsTangent w → ∃! W, u.IsDiff W w := by sorry
