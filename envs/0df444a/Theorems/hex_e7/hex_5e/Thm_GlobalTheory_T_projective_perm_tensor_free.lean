-- Prove2me | Theorems.hex_e7.hex_5e.Thm_GlobalTheory_T_projective_perm_tensor_free
-- name    : GlobalTheory.T.projective_perm_tensor_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:30:56.068342+00:00
-- url     : https://prove2.me/theorems/e75e986e-80f0-5cbe-b36c-52c9a2906697
-- title:
--   T: projective perm tensor free
-- statement:
--   The T construction uses the projective perm tensor free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ProjectivePermTensorFree.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ProjectivePermTensorFree.lean#L50-L53

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_d3.hex_7d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ProjectivePermTensorFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab

theorem GlobalTheory.T.projective_perm_tensor_free : ∀ (k G : Type) [CommRing k] [Group G] (X ι : Type) [MulAction G X], Projective (permT X (Rep.free k G ι)) := by sorry
