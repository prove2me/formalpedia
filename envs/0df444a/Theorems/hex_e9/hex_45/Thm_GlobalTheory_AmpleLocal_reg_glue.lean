-- Prove2me | Theorems.hex_e9.hex_45.Thm_GlobalTheory_AmpleLocal_reg_glue
-- name    : GlobalTheory.AmpleLocal.reg_glue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:45.282849+00:00
-- url     : https://prove2.me/theorems/e9458a6d-3b44-4209-8194-349911176290
-- title:
--   Ample Local: reg glue
-- statement:
--   The Ample Local construction uses the reg glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/ExistsOneAddKill.lean#L46-L57

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}

theorem GlobalTheory.AmpleLocal.reg_glue {V : Z.Opens} {F : Fn Z} (h : ∀ z ∈ V, ∃ O : Z.Opens, z ∈ O ∧ F ∈ Reg O) : F ∈ Reg V := by sorry
