-- Prove2me | Theorems.hex_f5.hex_df.Thm_GlobalTheory_T_invariant_submodule_in_image_span
-- name    : GlobalTheory.T.invariant_submodule_in_image_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:01:49.060819+00:00
-- url     : https://prove2.me/theorems/f5df384f-43ac-549f-8a7a-398ac9f11963
-- title:
--   T: invariant submodule in image span
-- statement:
--   The T construction uses the invariant submodule in image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSubmoduleInImageSpanStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSubmoduleInImageSpanStatement.lean#L7-L11

import Mathlib
import Definitions.hex_a2.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpan
import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSubmoduleInImageSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invariant_submodule_in_image_span : ∀ (G U W : Type) [Group G] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G U) (ρ : Representation ℂ G W), π.IsIrreducible →
    ∀ M : Submodule ℂ W, (∀ g, ∀ w ∈ M, ρ g w ∈ M) → ∀ w ∈ M, w ∈ GlobalTheory.LocTypeGood.imgSpan π ρ →
      w ∈ Submodule.span ℂ {y | ∃ T : U →ₗ[ℂ] W, (∀ g, T ∘ₗ π g = ρ g ∘ₗ T) ∧ (∀ u, T u ∈ M) ∧ ∃ u, y = T u} := by sorry
