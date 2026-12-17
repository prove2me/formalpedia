-- Prove2me | Theorems.hex_e0.hex_58.Thm_GlobalTheory_GenFrame_tanPull_genB
-- name    : GlobalTheory.GenFrame.tanPull_genB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:04:21.984646+00:00
-- url     : https://prove2.me/theorems/e05818a7-7cbd-5457-a442-0e78e33fbdec
-- title:
--   Gen Frame: tan Pull gen B
-- statement:
--   The Gen Frame construction uses the tan Pull gen B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetBundleInvertibleSectionsLocal.lean#L175-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetBundleInvertibleSectionsLocal.lean#L175-L184

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabExtNormalStOfHomExtNormalSt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAffineLieBasisBaseChange
import Definitions.hex_1c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleInvertibleSectionsLocal
import Theorems.hex_9f.hex_ec.Thm_GlobalTheory_PolFin_tanPull_tanEquiv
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
open GlobalTheory GlobalTheory.GenFrame
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.FlagMod GlobalTheory.Reg
open GlobalTheory.PolFin (tanEquiv tanPull_tanEquiv)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Zs Y0 X0 : Scheme.{0}} {t₀ : SAB H Zs}
  {tY : SAB H Y0} {tX : SAB H X0} {p : Zs ⟶ Y0} {q : Zs ⟶ X0} (n₁ : SABMap t₀ tY p) (n₂ : SABMap t₀ tX q)
  {U' : X0.Opens} (hU' : IsAffineOpen U') {n : ℕ} (v₀ : Fin n → (Sp (DualNumber Γ(X0, U')) ⟶ tX.G.left))
  (hv : ∀ (R' : Type) [CommRing R'] (f : Γ(X0, U') →+* R') (G' : Over (Sp R')) [GrpObj G'] (φ : G'.left ⟶ tX.G.left),
    IsGrpPullback G' tX.G (spMap f ≫ hU'.fromSpec) φ → ∃ v' : Fin n → (epsR R' ⟶ G'),
      (∀ j, (v' j).left ≫ φ = spMap (ReciprocityTheory.ChartRestriction.G.Chart.dualMapR f) ≫ v₀ j) ∧ IsLieBasis v')
  {V : Zs.Opens} (hVU : V ≤ q ⁻¹ᵁ U')

theorem GlobalTheory.GenFrame.tanPull_genB (S S' : Type) [CommRing S] [CommRing S'] (φ : S →+* S') (z : Sp S ⟶ Zs) (z' : Sp S' ⟶ Zs)
    (h : ⊤ ≤ z ⁻¹ᵁ V) (h' : ⊤ ≤ z' ⁻¹ᵁ V) (e0 : spMap φ ≫ z = z') (e : spMap φ ≫ z ≫ p = z' ≫ p) (j : Fin n) :
    tanPull φ e (genB n₁ n₂ hU' v₀ hv hVU S z h j) = genB n₁ n₂ hU' v₀ hv hVU S' z' h' j := by sorry
