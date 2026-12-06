-- Prove2me | Theorems.hex_f6.hex_31.Thm_GlobalTheory_PPAS_sqToBase_comp_sqMap
-- name    : GlobalTheory.PPAS.sqToBase_comp_sqMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:35.391107+00:00
-- url     : https://prove2.me/theorems/f631927f-8967-5fa5-8c55-38ce37267cd4
-- title:
--   PPAS: sq To Base comp sq Map
-- statement:
--   The PPAS construction uses the sq To Base comp sq Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneCompOfIsGrpPullback.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneCompOfIsGrpPullback.lean#L57-L73

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open Limits (pullback)
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PPAS
variable {S S' : Scheme.{0}}

theorem GlobalTheory.PPAS.sqToBase_comp_sqMap {A : Over S} {A' : Over S'} {f : S' ⟶ S}
    {φ : A'.left ⟶ A.left} (w : φ ≫ A.hom = A'.hom ≫ f) {T : Scheme.{0}} (s : T ⟶ S')
    {ψ : ((Over.pullback s).obj A').left ⟶ ((Over.pullback (s ≫ f)).obj A).left}
    (w' : ψ ≫ ((Over.pullback (s ≫ f)).obj A).hom = ((Over.pullback s).obj A').hom ≫ 𝟙 T)
    (hψ : ψ ≫ pullback.fst A.hom (s ≫ f) = pullback.fst A'.hom s ≫ φ) :
    IndefiniteRowSideFullHecke.ZeroSectionBase.sqToBase A' s ≫ sqMap w = sqMap w' ≫ IndefiniteRowSideFullHecke.ZeroSectionBase.sqToBase A (s ≫ f) := by sorry
