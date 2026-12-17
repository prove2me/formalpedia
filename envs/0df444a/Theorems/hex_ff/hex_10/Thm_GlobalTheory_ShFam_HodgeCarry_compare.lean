-- Prove2me | Theorems.hex_ff.hex_10.Thm_GlobalTheory_ShFam_HodgeCarry_compare
-- name    : GlobalTheory.ShFam.HodgeCarry.compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:27.371995+00:00
-- url     : https://prove2.me/theorems/ff10e730-7cf2-55d6-b582-231fb6d6b6a3
-- title:
--   Hodge Carry: compare
-- statement:
--   The Hodge Carry construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHodgeMetricOffBoundary.lean#L29-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHodgeMetricOffBoundary.lean#L29-L162

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_a5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtIffIsDerivAt0
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqOfImHermFormEq
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHodgeMetricOffBoundary
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_FirstSlot_compare
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_LevelTheta_Above_compare
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_SecondPosition_compare
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.HodgeCarry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi MonoidalCategory CartesianMonoidalCategory MonObj

theorem GlobalTheory.ShFam.HodgeCarry.compare {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G']
    (hsm : Smooth G.hom) {f₁ f₂ : S' ⟶ S} {π₁ π₂ : G'.left ⟶ G.left} (h₁ : IsGrpPullback G' G f₁ π₁)
    (h₂ : IsGrpPullback G' G f₂ π₂) (x : Sp ℂ ⟶ S') {y₁ y₂ : Sp ℂ ⟶ S} (hy₁ : x ≫ f₁ = y₁) (hy₂ : x ≫ f₂ = y₂)
    {g : ℕ} {L₁ L₂ : Type} [AddCommGroup L₁] [AddCommGroup L₂] (P₁ : L₁ →+ (Fin g → ℂ)) (P₂ : L₂ →+ (Fin g → ℂ))
    (iP₁ : Function.Injective P₁) (iP₂ : Function.Injective P₂) (dP₁ : DiscreteTopology P₁.range)
    (dP₂ : DiscreteTopology P₂.range) (e₁ : (Fin g → ℂ) → (Over.mk y₁ ⟶ G)) (e₂ : (Fin g → ℂ) → (Over.mk y₂ ⟶ G))
    (ha₁ : ∀ z w, e₁ (z + w) = e₁ z * e₁ w) (ha₂ : ∀ z w, e₂ (z + w) = e₂ z * e₂ w)
    (hk₁ : ∀ z, e₁ z = 1 ↔ z ∈ P₁.range) (hk₂ : ∀ z, e₂ z = 1 ↔ z ∈ P₂.range)
    (hol₁ : IsHolTo Set.univ fun z => (e₁ z).left) (hol₂ : IsHolTo Set.univ fun z => (e₂ z).left)
    (hd₁ : (∀ w, ∃! v : epsPt y₁ ⟶ G, IsDerivAt0 (fun z => (e₁ z).left) w v.left) ∧
      ∀ v : epsPt y₁ ⟶ G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e₁ 0).left →
        ∃! w, IsDerivAt0 (fun z => (e₁ z).left) w v.left)
    (hd₂ : (∀ w, ∃! v : epsPt y₂ ⟶ G, IsDerivAt0 (fun z => (e₂ z).left) w v.left) ∧
      ∀ v : epsPt y₂ ⟶ G, spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ v.left = (e₂ 0).left →
        ∃! w, IsDerivAt0 (fun z => (e₂ z).left) w v.left) :
    ∃ (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (gam : L₁ ≃ₗ[ℤ] L₂) (lift : (Fin g → ℂ) → (Over.mk x ⟶ G')),
      (∀ z, (lift z).left ≫ π₁ = (e₁ z).left ∧ (lift z).left ≫ π₂ = (e₂ (h z)).left) ∧
      (∀ a, P₂ (gam a) = h (P₁ a)) ∧
      ∀ (w : Sp (DualNumber ℂ) ⟶ G'.left) (z : Fin g → ℂ), w ≫ G'.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x →
        IsDerivAt0 (fun z => (e₁ z).left) z (w ≫ π₁) → IsDerivAt0 (fun z => (e₂ z).left) (h z) (w ≫ π₂) := by sorry
