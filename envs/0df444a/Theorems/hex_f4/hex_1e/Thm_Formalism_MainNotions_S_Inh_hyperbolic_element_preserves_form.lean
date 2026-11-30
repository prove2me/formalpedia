-- Prove2me | Theorems.hex_f4.hex_1e.Thm_Formalism_MainNotions_S_Inh_hyperbolic_element_preserves_form
-- name    : Formalism.MainNotions.S.Inh.hyperbolic_element_preserves_form
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:37:56.313295+00:00
-- url     : https://prove2.me/theorems/f41ec33e-24bb-5dda-9d23-5d09cedf29b8
-- title:
--   Inh: hyperbolic element preserves form
-- statement:
--   The Inh construction uses the hyperbolic element preserves form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L204-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L204-L217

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

theorem Formalism.MainNotions.S.Inh.hyperbolic_element_preserves_form (ζ : ℂ) (hζ : 1 < Complex.normSq ζ) :
    (hyperbolicU11Element ζ)ᴴ * !![1, 0; 0, -1] * hyperbolicU11Element ζ = !![1, 0; 0, -1] := by sorry
