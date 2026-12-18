-- Prove2me | Theorems.hex_e6.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_AltCech_AltHom_homology___ea939c9617f7
-- name    : P2M_GlobalTheory_CompanionTheory_AltCech_AltHom_homology___ea939c9617f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:08:33.217115+00:00
-- url     : https://prove2.me/theorems/e6cd176d-62c4-5bc5-8c90-b62308f11e7f
-- title:
--   P2 M Global Theory Companion Theory Alt Cech Alt Hom homology   ea939c9617f7: P2 M Global Theory Companion Theory Alt Cech Alt Hom homology   ea939c9617f7
-- statement:
--   The P2 M Global Theory Companion Theory Alt Cech Alt Hom homology   ea939c9617f7 construction uses the P2 M Global Theory Companion Theory Alt Cech Alt Hom homology   ea939c9617f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverRestrictionBaseChange.lean#L251-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoverRestrictionBaseChange.lean#L251-L281

import Mathlib
import Definitions.hex_80.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SortSign
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_94.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverRestrictionBaseChange
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_79.hex_10.Thm_P2M_GlobalTheory_Cube_SemiHom_homology___79af601acfd5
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
universe v v' u u'
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltCech
open GlobalTheory GlobalTheory.PD
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R : Type u} {S : Type u'} [Ring R] [Ring S]

theorem P2M_GlobalTheory_CompanionTheory_AltCech_AltHom_homology___ea939c9617f7 {τ : κ → ι} {σ : R →+* S}
    {C : ShortComplex (Cube.{v} ι R)} {D : ShortComplex (Cube.{v'} κ S)}
    (hC : (C.map (cechFunctor ι R)).ShortExact) (hD : (D.map (cechFunctor κ S)).ShortExact)
    (ψ₁ : AltHom τ σ C.X₁ D.X₁) (ψ₂ : AltHom τ σ C.X₂ D.X₂) (ψ₃ : AltHom τ σ C.X₃ D.X₃)
    (hf : ∀ t x, ψ₂.app t ((C.f.app (t.image τ)).hom x) = (D.f.app t).hom (ψ₁.app t x))
    (hg : ∀ t x, ψ₃.app t ((C.g.app (t.image τ)).hom x) = (D.g.app t).hom (ψ₂.app t x))
    (p : ℕ) (x : (cechComplex C.X₃).homology p) :
    ψ₁.homology (p + 1) ((hC.δ p (p + 1) rfl).hom x) =
      (hD.δ p (p + 1) rfl).hom (ψ₃.homology p x) := by sorry

alias «GlobalTheory».«CompanionTheory».«AltCech».«AltHom».«homology_δ» := P2M_GlobalTheory_CompanionTheory_AltCech_AltHom_homology___ea939c9617f7
