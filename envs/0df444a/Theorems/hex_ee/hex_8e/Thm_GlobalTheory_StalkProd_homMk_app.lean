-- Prove2me | Theorems.hex_ee.hex_8e.Thm_GlobalTheory_StalkProd_homMk_app
-- name    : GlobalTheory.StalkProd.homMk_app
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:19:14.996927+00:00
-- url     : https://prove2.me/theorems/ee8eba1e-d93f-5772-9e6a-5ce29074be1c
-- title:
--   Stalk Prod: hom Mk app
-- statement:
--   The Stalk Prod construction uses the hom Mk app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromPullbackPiMapStalkLift.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromPullbackPiMapStalkLift.lean#L26-L29

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_ac.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromPullbackPiMapStalkLift
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.StalkProd
variable {X : Scheme.{u}}

theorem GlobalTheory.StalkProd.homMk_app {F G : X.Modules} (φ : ∀ U : X.Opens, Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U))
    (hφ : ∀ {U V : X.Opens} (i : V ⟶ U) (s : Γ(F, U)),
      φ V (F.presheaf.map i.op s) = G.presheaf.map i.op (φ U s)) (U : X.Opens) (s : Γ(F, U)) :
    (homMk φ hφ).app U s = φ U s := by sorry

attribute [defeq] GlobalTheory.StalkProd.homMk_app
