-- Prove2me | Theorems.hex_ff.hex_18.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_floor_succ_le_ten_mul_errorScale
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.floor_succ_le_ten_mul_errorScale
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:28:51.311374+00:00
-- url     : https://prove2.me/theorems/ff186b2e-d5b2-47a6-b1b3-a3088692e373
-- title:
--   Frobenius Power Series: floor succ le ten mul error Scale
-- statement:
--   The Frobenius Power Series construction uses the floor succ le ten mul error Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L153-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DivAddLogbLeEightMulErrorScale.lean#L153-L176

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.floor_succ_le_ten_mul_errorScale (l : ℕ) (hl : 11 ≤ l) (b wm S η : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (σ A : ℝ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 3 * Sg l (b + η + S) wm S η) (hA0 : 0 ≤ A)
    (hA : A ≤ (((b + η + S : ℕ) : ℝ) + η) / ((l : ℝ) - 1) + 1) :
    ((⌊(11 / 10 : ℝ) * (2 * σ + ((η : ℝ) + A) / l + 2 + Real.logb l (2 * ((b + η + S : ℕ) : ℝ)))⌋₊ + 1 : ℕ) : ℝ) ≤
      10 * Sg l (b + η + S) wm S η := by sorry
