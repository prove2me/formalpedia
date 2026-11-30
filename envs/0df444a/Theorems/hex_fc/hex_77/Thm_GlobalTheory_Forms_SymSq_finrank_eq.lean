-- Prove2me | Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
-- name    : GlobalTheory.Forms.SymSq.finrank_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:42:16.9965+00:00
-- url     : https://prove2.me/theorems/fc77eea4-2848-465d-a4ba-e0096f351ecd
-- title:
--   Sym Sq: finrank eq
-- statement:
--   The Sym Sq construction uses the finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L295-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/GlActionMemBalFormsOfSemilinear.lean#L295-L299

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
variable {S : Type*} [Semiring S] (Y : Type*) [AddCommGroup Y]
open GlobalTheory.Forms.SymSq
variable {Y}
variable {A : Type*} [AddCommGroup A] [Module S A]

theorem GlobalTheory.Forms.SymSq.finrank_eq [Module.Finite ℤ Y] [Module.Free ℤ Y] :
    Module.finrank ℤ (SymSq Y) = (Module.finrank ℤ Y + 1).choose 2 := by sorry
