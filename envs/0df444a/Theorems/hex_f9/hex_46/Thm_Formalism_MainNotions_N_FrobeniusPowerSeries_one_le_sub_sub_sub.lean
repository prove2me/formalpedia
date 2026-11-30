-- Prove2me | Theorems.hex_f9.hex_46.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_one_le_sub_sub_sub
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.one_le_sub_sub_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:28:33.698012+00:00
-- url     : https://prove2.me/theorems/f946c52f-3ec5-5f1f-b3ca-89093a1c5fd0
-- title:
--   Frobenius Power Series: one le sub sub sub
-- statement:
--   The Frobenius Power Series construction uses the one le sub sub sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L178-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L178-L195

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.one_le_sub_sub_sub (l : ℕ) (hl : 11 ≤ l) (b wm S η b₁ : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hb₁ : b ≤ b₁) (hsm : 40 * Sg l (b + η + S) wm S η ≤ (b : ℝ) / 4) (A s₁ : ℝ)
    (hA : A ≤ (((b + η + S : ℕ) : ℝ) + η) / ((l : ℝ) - 1) + 1) (hs₁ : s₁ ≤ 10 * Sg l (b + η + S) wm S η) :
    1 ≤ (b₁ : ℝ) - η - A - s₁ + 1 := by sorry
