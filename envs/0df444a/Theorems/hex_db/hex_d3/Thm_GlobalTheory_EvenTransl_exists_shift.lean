-- Prove2me | Theorems.hex_db.hex_d3.Thm_GlobalTheory_EvenTransl_exists_shift
-- name    : GlobalTheory.EvenTransl.exists_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:31:05.010732+00:00
-- url     : https://prove2.me/theorems/dbd35b56-576c-53f5-a350-bc556d30ca9e
-- title:
--   Even Transl: exists shift
-- statement:
--   The Even Transl construction uses the exists shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoTranslateEvenCubicalBundle.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOrderTwoTranslateEvenCubicalBundle.lean#L67-L86

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenTransl
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Definitions.hex_32.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenCubicalTrivialisationLiftNilpotent
import Definitions.hex_2d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOneLeft
import Definitions.hex_7b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericFibreCardTorsionCubicalPairingPerfect
import Definitions.hex_6e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueBiTriv
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalWeilPairingEqAbelianPartImage
import Definitions.hex_d8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivOfIsLBSplitTorus
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubTriv
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_39.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoTranslateEvenCubicalBundle
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_d6.hex_6e.Thm_GlobalTheory_SectionCount_PolyHom_exists_shift
import Theorems.hex_66.hex_7a.Thm_GlobalTheory_UU_SchurComp_exists_shift
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTransl
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
variable {G : Over S} [GrpObj G] [IsCommMonObj G] {i : splitTorus S X ⟶ G} [IsMonHom i]

theorem GlobalTheory.EvenTransl.exists_shift [ConnectedSpace S] [Module.Free ℤ X] {P : CP G} (σ : CubTriv P.c i) :
    ∃ χ : X, ∀ (T : Over S) (x : T ⟶ splitTorus S X) (z : T.left) (J), Good P.L.L z J →
      val σ.s (x⁻¹).left z J =
        gm (𝟙 T.left) z ⊤ (chV x χ) * (val P.sym (x ≫ i).left z J * val σ.s x.left z J) := by sorry
