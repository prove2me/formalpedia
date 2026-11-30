-- Prove2me | Theorems.hex_ea.hex_d8.Thm_GlobalTheory_T_span_extendScalars_inf_eq_bot_of_inf_eq_bot
-- name    : GlobalTheory.T.span_extendScalars_inf_eq_bot_of_inf_eq_bot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:54:21.584514+00:00
-- url     : https://prove2.me/theorems/ead8f0f4-8d5a-4eb4-b8f8-f5f602d83587
-- title:
--   T: span extend Scalars inf eq bot of inf eq bot
-- statement:
--   The T construction uses the span extend Scalars inf eq bot of inf eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanExtendScalarsInfEqBotOfInfEqBotStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanExtendScalarsInfEqBotOfInfEqBotStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanExtendScalarsInfEqBotOfInfEqBot
import Mathlib
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanExtendScalarsInfEqBotOfInfEqBotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.span_extendScalars_inf_eq_bot_of_inf_eq_bot : ∀ {k : Type} [Field k] {L : Type} [Field L] (f : k →+* L) {a : ℕ} (W₁ W₂ : Submodule k (Fin a → k)), W₁ ⊓ W₂ = ⊥ → Submodule.span L ((fun v => f ∘ v) '' (W₁ : Set (Fin a → k))) ⊓ Submodule.span L ((fun v => f ∘ v) '' (W₂ : Set (Fin a → k))) = ⊥ := by sorry
