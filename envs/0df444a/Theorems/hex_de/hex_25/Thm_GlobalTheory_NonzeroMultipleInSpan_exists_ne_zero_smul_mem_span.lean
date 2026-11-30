-- Prove2me | Theorems.hex_de.hex_25.Thm_GlobalTheory_NonzeroMultipleInSpan_exists_ne_zero_smul_mem_span
-- name    : GlobalTheory.NonzeroMultipleInSpan.exists_ne_zero_smul_mem_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:05:56.519787+00:00
-- url     : https://prove2.me/theorems/de25a29a-6f66-4685-9032-3bf185f3391d
-- title:
--   Nonzero Multiple In Span: exists ne zero smul mem span
-- statement:
--   The Nonzero Multiple In Span construction uses the exists ne zero smul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroSmulMemSpan.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroSmulMemSpan.lean#L7-L34

import Mathlib
import Definitions.hex_be.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroSmulMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NonzeroMultipleInSpan
open NumberField

theorem GlobalTheory.NonzeroMultipleInSpan.exists_ne_zero_smul_mem_span {LL : Type} [Field LL] [NumberField LL] {n : ℕ}
    (T : Set (Fin n → LL)) :
    ∀ x ∈ Submodule.span LL T, ∃ d : 𝓞 LL, d ≠ 0 ∧ d • x ∈ Submodule.span (𝓞 LL) T := by sorry
