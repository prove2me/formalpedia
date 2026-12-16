-- Prove2me | Theorems.hex_fc.hex_68.Thm_GlobalTheory_QuotModel_exists_iso
-- name    : GlobalTheory.QuotModel.exists_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:40:45.703766+00:00
-- url     : https://prove2.me/theorems/fc680461-ff5a-5d62-a97b-2175056d204a
-- title:
--   Quot Model: exists iso
-- statement:
--   The Quot Model construction uses the exists iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyGoodReductionExtension.lean#L215-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyGoodReductionExtension.lean#L215-L229

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_26.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsAbelianSchemeModelOfIsogenyDedekind
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsQuotientByFiniteGroupOfSections
import Definitions.hex_33.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueFactorThroughEtaleIsogenyReduced
import Definitions.hex_c7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUnramifiedAlmostAll
import Definitions.hex_2f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismTrivialOnReducedKernel
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_f5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMonHomFactorOfFlatSurjective
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_f4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfSurjective
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeOrdVpBaseChangeOfNeBot
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_fa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyGoodReductionExtension
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_CoordToExt_exists_iso
import Theorems.hex_ef.hex_67.Thm_GlobalTheory_Ex_AbPartIso_exists_iso
import Theorems.hex_c9.hex_d5.Thm_GlobalTheory_Ex_AllLevels_exists_iso
import Theorems.hex_d8.hex_2e.Thm_GlobalTheory_FamSpan_exists_iso
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_FormalExt_exists_iso
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_GenericIso_GenericRel_exists_iso
import Theorems.hex_bb.hex_d2.Thm_GlobalTheory_LN_PreUnique_exists_iso
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_MapToProj_exists_iso
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_ProjVar_Var_exists_iso
import Theorems.hex_91.hex_91.Thm_GlobalTheory_Published_FormalAlgebraisation_Morphisms_exists_iso
import Theorems.hex_ee.hex_97.Thm_GlobalTheory_SectionAut_exists_iso
import Theorems.hex_21.hex_ff.Thm_GlobalTheory_SpecialAmple_exists_iso
import Theorems.hex_73.hex_55.Thm_GlobalTheory_ThickIso_exists_iso
import Theorems.hex_e0.hex_0f.Thm_GlobalTheory_TopOfFamily_exists_iso
import Theorems.hex_c6.hex_74.Thm_GlobalTheory_ZH_IsoCone_exists_iso
import Theorems.hex_b1.hex_92.Thm_GlobalTheory_ZH_ThetaData_exists_iso
import Theorems.hex_98.hex_3e.Thm_GlobalTheory_ZM_SFam_exists_iso
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.QuotModel

theorem GlobalTheory.QuotModel.exists_iso (A Y Y' : Over (Sp ℂ)) [GrpObj A] [GrpObj Y] [GrpObj Y'] (hA : IsAbelianScheme A)
    [IsSeparated Y.hom] [IsSeparated Y'.hom] (u : A ⟶ Y) (f : A ⟶ Y') [IsMonHom u] [IsMonHom f]
    [IsFinite u.left] [Flat u.left] [Surjective u.left] [IsFinite f.left] [Flat f.left] [Surjective f.left]
    (N : ℕ) (hN : 1 ≤ N)
    (hu : ∀ (T : Over (Sp ℂ)) (x : T ⟶ A), x ≫ u = 1 → x ^ N = 1)
    (hf : ∀ (T : Over (Sp ℂ)) (x : T ⟶ A), x ≫ f = 1 → x ^ N = 1)
    (h : ∀ x : 𝟙_ (Over (Sp ℂ)) ⟶ A, x ≫ u = 1 ↔ x ≫ f = 1) :
    ∃ e : Y ≅ Y', IsMonHom e.hom ∧ u ≫ e.hom = f := by sorry
