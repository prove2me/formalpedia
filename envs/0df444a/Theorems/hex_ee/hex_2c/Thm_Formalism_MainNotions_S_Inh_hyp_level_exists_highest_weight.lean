-- Prove2me | Theorems.hex_ee.hex_2c.Thm_Formalism_MainNotions_S_Inh_hyp_level_exists_highest_weight
-- name    : Formalism.MainNotions.S.Inh.hyp_level_exists_highest_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:08:29.920141+00:00
-- url     : https://prove2.me/theorems/ee2c449f-6e47-54fb-8aab-fddf6d20b872
-- title:
--   Inh: hyp level exists highest weight
-- statement:
--   The Inh construction uses the hyp level exists highest weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L588-L592
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L588-L592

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

theorem Formalism.MainNotions.S.Inh.hyp_level_exists_highest_weight (k0 r : ℕ) (h : HighestWeightTheoremUnitary (k0 + 1)) :
    ∃ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ), L.k0 = k0 ∧ L.r = r ∧ HypC L u u' I := by sorry
