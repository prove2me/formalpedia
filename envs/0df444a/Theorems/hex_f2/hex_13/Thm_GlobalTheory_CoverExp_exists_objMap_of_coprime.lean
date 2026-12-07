-- Prove2me | Theorems.hex_f2.hex_13.Thm_GlobalTheory_CoverExp_exists_objMap_of_coprime
-- name    : GlobalTheory.CoverExp.exists_objMap_of_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:18.933533+00:00
-- url     : https://prove2.me/theorems/f2131b58-b539-55f4-9ba1-4f8ca9a076c0
-- title:
--   Cover Exp: exists obj Map of coprime
-- statement:
--   The Cover Exp construction uses the exists obj Map of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsObjMapOfCoprime.lean#L93-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsObjMapOfCoprime.lean#L93-L110

import Mathlib
import Definitions.hex_4e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PointEqIffIsometryClosed
import Definitions.hex_1e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArithmeticCMKnownTheoremsProof
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointExpEqOfIsometry
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_0a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SabMapCancelAndCompOver
import Definitions.hex_32.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsObjMapOfCoprime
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
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.CoverExp
open GlobalTheory.UnifPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}

theorem GlobalTheory.CoverExp.exists_objMap_of_coprime {D : Datum H} {l : Level H} (hA : l.A = 1) {B : Type} [CommRing B] {b : Base l B}
    {S : Scheme.{0}} {s : S ⟶ Sp B} (o₁ o₂ : Obj D l b s) (m : SABMap o₁.t o₂.t (𝟙 S)) (J : Ideal (𝓞 E))
    (hJ : l.Mb ⊔ J = ⊤)
    (h₁ : ∀ a ∈ J • (⊤ : Submodule (𝓞 E) D.La), (o₁.eta a).left ≫ m.φ = (o₂.eta a).left)
    (h₂ : (1 : 𝟙_ (Over S) ⟶ o₁.t.G).left ≫ m.φ = (1 : 𝟙_ (Over S) ⟶ o₂.t.G).left) :
    ∃ n : ObjMap o₁ o₂ (𝟙 S), n.toSABMap.φ = m.φ := by sorry
