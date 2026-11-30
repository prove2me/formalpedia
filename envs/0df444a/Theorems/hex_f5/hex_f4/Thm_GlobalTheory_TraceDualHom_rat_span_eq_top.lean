-- Prove2me | Theorems.hex_f5.hex_f4.Thm_GlobalTheory_TraceDualHom_rat_span_eq_top
-- name    : GlobalTheory.TraceDualHom.rat_span_eq_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:22.216029+00:00
-- url     : https://prove2.me/theorems/f5f4ae65-0d5d-5249-b0d2-10ff9fb3ee80
-- title:
--   Trace Dual Hom: rat span eq top
-- statement:
--   The Trace Dual Hom construction uses the rat span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentSmulMemOfTraceIntegral.lean#L35-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentSmulMemOfTraceIntegral.lean#L35-L59

import Mathlib
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentSmulMemOfTraceIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.TraceDualHom

theorem GlobalTheory.TraceDualHom.rat_span_eq_top (E : Type) [Field E] [NumberField E] (a : ℕ)
    (A : Submodule (𝓞 E) (Fin a → E)) (hA : Submodule.span E (A : Set (Fin a → E)) = ⊤) :
    Submodule.span ℚ (A : Set (Fin a → E)) = ⊤ := by sorry
