-- Prove2me | Theorems.hex_f6.hex_63.Thm_GlobalTheory_CurveDens_resM_app_eq_smul
-- name    : GlobalTheory.CurveDens.resM_app_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:12:01.241491+00:00
-- url     : https://prove2.me/theorems/f6630567-db66-5840-bd54-a97aa86a6efb
-- title:
--   Curve Dens: res M app eq smul
-- statement:
--   The Curve Dens construction uses the res M app eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousCosSqAngleFunction.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousCosSqAngleFunction.lean#L59-L65

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_af.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunction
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory.Twist (resM resM_resM)
open GlobalTheory GlobalTheory.CurveDens
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {V L L' : X.Modules} {r : ℕ} (h : Met p σ V r)

theorem GlobalTheory.CurveDens.resM_app_eq_smul (l : L ⟶ V) (c : Chart L 1) {U W T : X.Opens} (hW : W ≤ c.U)
    (hT : T ≤ W) (hU : T ≤ U) (s : Γ(L, U)) :
    ∃ f : Γ(X, T), resM V hU (l.app U s) = f • resM V hT (frameImg l c hW) := by sorry
