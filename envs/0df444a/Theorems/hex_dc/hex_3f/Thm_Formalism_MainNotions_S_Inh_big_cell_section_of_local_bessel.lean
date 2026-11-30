-- Prove2me | Theorems.hex_dc.hex_3f.Thm_Formalism_MainNotions_S_Inh_big_cell_section_of_local_bessel
-- name    : Formalism.MainNotions.S.Inh.big_cell_section_of_local_bessel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:12:41.398045+00:00
-- url     : https://prove2.me/theorems/dc3fcc4d-2a2b-40e6-9432-c4b7e476aeed
-- title:
--   Inh: big cell section of local bessel
-- statement:
--   The Inh construction uses the big cell section of local bessel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L866-L867
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L866-L867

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

theorem Formalism.MainNotions.S.Inh.big_cell_section_of_local_bessel {k0 r : ℕ} (L : LocBessel (k0 + 1) r) : ∃ μsec, IsSection (k0 + 1) r L.z L.z' μsec := by sorry
