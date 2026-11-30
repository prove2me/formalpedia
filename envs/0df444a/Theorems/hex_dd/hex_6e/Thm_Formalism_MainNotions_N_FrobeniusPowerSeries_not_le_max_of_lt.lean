-- Prove2me | Theorems.hex_dd.hex_6e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_not_le_max_of_lt
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.not_le_max_of_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:28:49.399438+00:00
-- url     : https://prove2.me/theorems/dd6e90cb-038c-4296-b78f-421208efd530
-- title:
--   Frobenius Power Series: not le max of lt
-- statement:
--   The Frobenius Power Series construction uses the not le max of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L197-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L197-L212

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.not_le_max_of_lt (l : ℕ) (hl : 11 ≤ l) (h : ℕ) (h1 : 1 ≤ h) (σ A s₁ η b₁ y : ℝ) (hσ0 : 0 ≤ σ)
    (hA0 : 0 ≤ A) (hη0 : 0 ≤ η) (hy1 : 1 ≤ y) (hy : y ≤ b₁ / l) (hy2 : y ≤ 2 * h)
    (hs₁ : (11 / 10 : ℝ) * (2 * σ + (η + A) / l + 2 + Real.logb l (2 * (h : ℝ))) < s₁) :
    ¬ (s₁ - 2 * σ ≤ max 0 (y - (b₁ - η - A - s₁ + 1) / l + 2 + Real.logb l y)) := by sorry
