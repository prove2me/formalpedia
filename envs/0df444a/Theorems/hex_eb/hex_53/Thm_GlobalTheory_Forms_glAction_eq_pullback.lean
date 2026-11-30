-- Prove2me | Theorems.hex_eb.hex_53.Thm_GlobalTheory_Forms_glAction_eq_pullback
-- name    : GlobalTheory.Forms.glAction_eq_pullback
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:38:03.154259+00:00
-- url     : https://prove2.me/theorems/eb537556-be38-5427-bd62-7858cf653882
-- title:
--   Forms: gl Action eq pullback
-- statement:
--   The Forms construction uses the gl Action eq pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L142-L143

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable (S : Type*) [Semiring S] {Y Y' Y'' : Type*} [AddCommGroup Y] [AddCommGroup Y']
  [AddCommGroup Y''] (A : Type*) [AddCommGroup A] [Module S A]
variable {S A}

theorem GlobalTheory.Forms.glAction_eq_pullback (g : Y ≃ₗ[ℤ] Y) (b : Bil Y A) :
    glAction S Y A g b = pullback S A g.symm.toLinearMap b := by sorry
