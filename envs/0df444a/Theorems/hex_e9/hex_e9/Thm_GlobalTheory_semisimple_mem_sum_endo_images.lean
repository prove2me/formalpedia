-- Prove2me | Theorems.hex_e9.hex_e9.Thm_GlobalTheory_semisimple_mem_sum_endo_images
-- name    : GlobalTheory.semisimple_mem_sum_endo_images
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:37:14.864133+00:00
-- url     : https://prove2.me/theorems/e9e96df1-da97-4fd3-8ee4-ce8eed7e1b0b
-- title:
--   Global Theory: semisimple mem sum endo images
-- statement:
--   The Global Theory construction uses the semisimple mem sum endo images property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleAnnihilatorSpanEndomorphisms.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleAnnihilatorSpanEndomorphisms.lean#L5-L37

import Mathlib
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleAnnihilatorSpanEndomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.semisimple_mem_sum_endo_images (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M]
    (hM : IsSemisimpleModule R M) (n : ℕ) (w : Fin n → M) (v : M)
    (h : ∀ a : R, (∀ j, a • w j = 0) → a • v = 0) :
    ∃ f : Fin n → (M →ₗ[R] M), v = ∑ j, f j (w j) := by sorry
