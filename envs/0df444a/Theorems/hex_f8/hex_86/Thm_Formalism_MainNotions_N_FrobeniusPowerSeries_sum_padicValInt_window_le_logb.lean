-- Prove2me | Theorems.hex_f8.hex_86.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_sum_padicValInt_window_le_logb
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValInt_window_le_logb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:36:35.265356+00:00
-- url     : https://prove2.me/theorems/f886524f-854e-4aed-82a2-474cc8dd4ede
-- title:
--   Frobenius Power Series: sum padic Val Int window le logb
-- statement:
--   The Frobenius Power Series construction uses the sum padic Val Int window le logb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L186-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ExistsSumPadicValIntWindowEq.lean#L186-L202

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.sum_padicValInt_window_le_logb (l : ℕ) [Fact l.Prime] (a : ℤ) (S N : ℕ) (hN : 1 ≤ N)
    (ha : ∀ i ∈ Finset.Ico a (a + S), i ≠ 0 ∧ |i| ≤ (N : ℤ)) :
    ((∑ i ∈ Finset.Ico a (a + S), padicValInt l i : ℕ) : ℝ) ≤
      S / ((l : ℝ) - 1) + Real.logb l N := by sorry
