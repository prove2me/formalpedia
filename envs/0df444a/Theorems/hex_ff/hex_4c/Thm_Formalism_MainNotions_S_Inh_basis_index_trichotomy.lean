-- Prove2me | Theorems.hex_ff.hex_4c.Thm_Formalism_MainNotions_S_Inh_basis_index_trichotomy
-- name    : Formalism.MainNotions.S.Inh.basis_index_trichotomy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:04.797928+00:00
-- url     : https://prove2.me/theorems/ff4c7ca7-f9e0-5d9b-bb6c-73f6dd8af9b0
-- title:
--   Inh: basis index trichotomy
-- statement:
--   The Inh construction uses the basis index trichotomy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L955-L963
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L955-L963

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
variable (k r : ℕ)

theorem Formalism.MainNotions.S.Inh.basis_index_trichotomy (i : Fin (2 * r + k + 1)) :
    (∃ a, i = eI k r a) ∨ (∃ a, i = esI k r a) ∨ ∃ c, i = wI k r c := by sorry
