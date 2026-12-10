-- Prove2me | Theorems.hex_f8.hex_30.Thm_GlobalTheory_LieIndex_exists_basis
-- name    : GlobalTheory.LieIndex.exists_basis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T21:05:53.025961+00:00
-- url     : https://prove2.me/theorems/f830a16d-d949-530f-b196-61608866c12b
-- title:
--   Lie Index: exists basis
-- statement:
--   The Lie Index construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearPatPoint.lean#L54-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemilinearPatPoint.lean#L54-L124

import Mathlib
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearMemSpan
import Definitions.hex_85.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodPointDimOne
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_45.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLattices
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegEigLatEqOfIso
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_3b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOfLeOfISupIndep
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearPatPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_BoxSpan_exists_basis
import Theorems.hex_51.hex_f0.Thm_GlobalTheory_FamAlg_exists_basis
import Theorems.hex_53.hex_03.Thm_GlobalTheory_FormalChartOf_exists_basis
import Theorems.hex_af.hex_80.Thm_GlobalTheory_GenericFreeness_IsBasisAway_exists_basis
import Theorems.hex_6b.hex_ea.Thm_GlobalTheory_IntegralCombination_exists_basis
import Theorems.hex_f1.hex_db.Thm_GlobalTheory_LocalQuad_FiveVar_exists_basis
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_OneBasis_Bridge_exists_basis
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_78.hex_ea.Thm_GlobalTheory_SecBasis_exists_basis
import Theorems.hex_58.hex_cc.Thm_GlobalTheory_SectionLimit_exists_basis
import Theorems.hex_4c.hex_fe.Thm_GlobalTheory_TateSeq_exists_basis
import Theorems.hex_f2.hex_55.Thm_GlobalTheory_ThetaReal_UnivBasis_exists_basis
import Theorems.hex_a8.hex_fc.Thm_GlobalTheory_VVRank_exists_basis
import Theorems.hex_3e.hex_9c.Thm_GlobalTheory_ValuesTorsion_exists_basis
import Theorems.hex_b7.hex_1a.Thm_GlobalTheory_ZH_MinorBundle_exists_basis
import Theorems.hex_f2.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMeanContinuity_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap GlobalTheory.FlatCM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieIndex
variable {O : Type} [CommRing O] {G : Over (Sp O)} [GrpObj G] [IsCommMonObj G]
variable {K : Type} [Field K] [NumberField K] {C : Type} [Field C] [Algebra O C] {i : K →+* C} {j : 𝓞 K →+* O}
  {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) {φ : G.left ⟶ P.A.left}

theorem GlobalTheory.LieIndex.exists_basis [IsLocalRing O] (hj : ∀ a, algebraMap O C (j a) = i a) (hφ : IsGrpPullback G P.A (spMap j) φ) :
    ∃ (e : Fin F.P₀.g → (epsR O ⟶ G)) (M : Matrix (Fin F.P₀.g) (Fin F.P₀.g) K), IsLieBasis e ∧ M.det ≠ 0 ∧
      (∀ k, i ∘ M k ∈ Submodule.span O ((fun c => i ∘ c) '' (F.lieLat : Set (Fin F.P₀.g → K)))) ∧
      ∀ u c x, F.IsCoord u c → IsVecOver j φ u x →
        ∃ a, IsLieComb a e x ∧ i ∘ c = ∑ k, a k • (i ∘ M k) := by sorry
