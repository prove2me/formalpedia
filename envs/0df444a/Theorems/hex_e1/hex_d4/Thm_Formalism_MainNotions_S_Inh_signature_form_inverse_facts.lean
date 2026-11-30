-- Prove2me | Theorems.hex_e1.hex_d4.Thm_Formalism_MainNotions_S_Inh_signature_form_inverse_facts
-- name    : Formalism.MainNotions.S.Inh.signature_form_inverse_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:49.425032+00:00
-- url     : https://prove2.me/theorems/e1d44b3f-d576-564c-8f42-dc72d10d4b28
-- title:
--   Inh: signature form inverse facts
-- statement:
--   The Inh construction uses the signature form inverse facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L802-L814
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L802-L814

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.S.Inh.signature_form_inverse_facts {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hB : Bᴴ * Hb k * B = Hb k) :
    (Hb k * Bᴴ * Hb k) * B = 1 ∧ (Hb k * Bᴴ * Hb k)ᴴ * Hb k * (Hb k * Bᴴ * Hb k) = Hb k := by sorry
