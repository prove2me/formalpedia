-- Prove2me | Theorems.hex_ed.hex_51.Thm_GlobalTheory_HodgePull_form_omegaBase
-- name    : GlobalTheory.HodgePull.form_omegaBase
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:32.021703+00:00
-- url     : https://prove2.me/theorems/ed5140cc-db45-5bda-978e-bb38471a42c8
-- title:
--   Hodge Pull: form omega Base
-- statement:
--   The Hodge Pull construction uses the form omega Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRiemannDataPull.lean#L83-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRiemannDataPull.lean#L83-L96

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_91.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRiemannDataPull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
noncomputable section
open GlobalTheory GlobalTheory.HodgePull
open GlobalTheory.Points GlobalTheory.HermFrame

theorem GlobalTheory.HodgePull.form_omegaBase : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (Y : Scheme.{0}) (q : Y ⟶ Sp k) (π : Y ⟶ X) (hπ : π ≫ p = q) (P : PPAS X) (P' : PPAS Y) (φ : P'.A.left ⟶ P.A.left) (hφ : IsGrpPullback P'.A P.A π φ), P'.g = P.g → P'.IsPull P π φ → ∀ (t : ℝ) (h : VMetric p (LieVB.omega P.A) P.g) (h' : VMetric q (LieVB.omega P'.A) P'.g), P.IsDualRiemann t h → P'.IsDualRiemann t h' → ∀ (σ : k →+* ℂ) (U : Y.Opens) (s s' : Γ((Scheme.Modules.pullback π).obj (LieVB.omega P.A), U)), ∀ z ∈ ptsIn q σ U, (h'.met σ).form ((LieVB.omegaBase hφ).app U s) ((LieVB.omegaBase hφ).app U s') z = ((h.pull π hπ).met σ).form s s' z := by sorry
