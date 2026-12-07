-- Prove2me | Theorems.hex_ee.hex_16.Thm_GlobalTheory_LineQuot_desc_app
-- name    : GlobalTheory.LineQuot.desc_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:02:00.804933+00:00
-- url     : https://prove2.me/theorems/ee163f13-3f3e-588b-a8c5-221e0fa3a6ee
-- title:
--   Line Quot: desc app
-- statement:
--   The Line Quot construction uses the desc app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRelationUniqueQuotient.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRelationUniqueQuotient.lean#L19-L30

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_5f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRelationUniqueQuotient
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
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
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineQuot
open GlobalTheory.Twist (resM app_resM sec_ext_of_cover)
attribute [local instance] Abelian.hasFiniteBiproducts
variable {T : Scheme.{0}} {L Q : T.Modules} {N : ℕ}

theorem GlobalTheory.LineQuot.desc_app (s : Fin (N + 1) → (L ⟶ Q)) (V : T.Opens) (t : Γ(⨁ fun _ : Fin (N + 1) => L, V)) :
    (biproduct.desc s).app V t = ∑ m, (s m).app V ((biproduct.π (fun _ : Fin (N + 1) => L) m).app V t) := by sorry
