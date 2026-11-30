-- Prove2me | Theorems.hex_eb.hex_b2.Thm_GlobalTheory_Forms_smul_smul_self_of_norm
-- name    : GlobalTheory.Forms.smul_smul_self_of_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:30:04.993526+00:00
-- url     : https://prove2.me/theorems/ebb21832-8b3d-58f8-8164-86a1c854a30e
-- title:
--   Forms: smul smul self of norm
-- statement:
--   The Forms construction uses the smul smul self of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L452-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L452-L454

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
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]

theorem GlobalTheory.Forms.smul_smul_self_of_norm {b : Bil Y A} (hb : b ∈ balForms S O Y A) {w : O} {n : ℤ}
    (hn : (n : O) = w * star w) (y : Y) : b (w • y) (w • y) = n • b y y := by sorry
