-- Prove2me | Theorems.hex_e6.hex_4b.Thm_GlobalTheory_TestFibre_exists_norm_FF_eq
-- name    : GlobalTheory.TestFibre.exists_norm_FF_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:05:45.351189+00:00
-- url     : https://prove2.me/theorems/e64b5f57-8f3b-515f-b88d-3e8bc40fd26b
-- title:
--   Test Fibre: exists norm FF eq
-- statement:
--   The Test Fibre construction uses the exists norm FF eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsNormTorsionSumShortestVectorEq.lean#L88-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsNormTorsionSumShortestVectorEq.lean#L88-L190

import Mathlib
import Definitions.hex_1d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSpaceValuesIntegralTorsionBoundShortestVecStatement
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_f2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtFormalTorsion
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ShortestVectorStrictOfMul
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_ae.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelValuationDataStatement
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionPointsGroupPairingStatement
import Definitions.hex_4e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemTestSectionsOnGeometricFibreStatement
import Definitions.hex_ad.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFibreSectionValueInFrameLinearUniqueExistsStatement
import Definitions.hex_25.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemOrthogonalLabelsAreTorusPointsStatement
import Definitions.hex_dc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusOperatorEigenOfExpansionSingleClassStatement
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemWeightProjectorFixesEigenvectorStatement
import Definitions.hex_02.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralBasisCombinationOfIntegralFamilyStatement
import Definitions.hex_af.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormThetaConstantLePrimitiveGeneratorScaleStatement
import Definitions.hex_5b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValLeOfValuedSumAgainstCharactersStatement
import Definitions.hex_45.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemSumCharacterOrthogonalEqZeroStatement
import Definitions.hex_04.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemExistsRootOfUnitySumNormAttainedStatement
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormTorsionSumShortestVectorEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TestFibre
set_option maxHeartbeats 1000000

theorem GlobalTheory.TestFibre.exists_norm_FF_eq : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → (∀ α : u.D.toPre.X, (∀ v₀, l.q α ≤ l.q (α + S.N • v₀)) → ∃ (k : _) (hk : S.FF _ (l.wt α) k ∈ S.R), ‖y₀ ⟨S.FF _ (l.wt α) k, hk⟩‖ = S.delta y₀ * Real.exp (-(l.q α / S.N))) := by sorry
