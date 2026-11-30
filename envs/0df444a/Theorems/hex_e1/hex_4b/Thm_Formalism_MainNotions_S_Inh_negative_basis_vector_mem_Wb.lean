-- Prove2me | Theorems.hex_e1.hex_4b.Thm_Formalism_MainNotions_S_Inh_negative_basis_vector_mem_Wb
-- name    : Formalism.MainNotions.S.Inh.negative_basis_vector_mem_Wb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:37:37.279271+00:00
-- url     : https://prove2.me/theorems/e14bf78e-39ec-5178-a814-f6cc9e64d361
-- title:
--   Inh: negative basis vector mem Wb
-- statement:
--   The Inh construction uses the negative basis vector mem Wb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L135-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L135-L142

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

theorem Formalism.MainNotions.S.Inh.negative_basis_vector_mem_Wb (k0 r : ℕ) : inWb (k0 + 1) r (negativeBasisVector k0 r) := by sorry
