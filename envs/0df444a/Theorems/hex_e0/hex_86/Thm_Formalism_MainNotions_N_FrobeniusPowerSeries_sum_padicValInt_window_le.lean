-- Prove2me | Theorems.hex_e0.hex_86.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_sum_padicValInt_window_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValInt_window_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:16.458784+00:00
-- url     : https://prove2.me/theorems/e086564a-0ed3-5205-9f2f-05b1f77be63a
-- title:
--   Frobenius Power Series: sum padic Val Int window le
-- statement:
--   The Frobenius Power Series construction uses the sum padic Val Int window le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L166-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L166-L184

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValInt_window_le (l : ℕ) [Fact l.Prime] (a : ℤ) (S N : ℕ)
    (ha : ∀ i ∈ Finset.Ico a (a + S), i ≠ 0 ∧ |i| ≤ (N : ℤ)) :
    ((∑ i ∈ Finset.Ico a (a + S), padicValInt l i : ℕ) : ℝ) ≤ N / ((l : ℝ) - 1) := by sorry
