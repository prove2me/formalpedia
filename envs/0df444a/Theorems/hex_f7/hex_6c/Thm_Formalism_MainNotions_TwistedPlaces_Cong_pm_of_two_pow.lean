-- Prove2me | Theorems.hex_f7.hex_6c.Thm_Formalism_MainNotions_TwistedPlaces_Cong_pm_of_two_pow
-- name    : Formalism.MainNotions.TwistedPlaces.Cong.pm_of_two_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:02.526619+00:00
-- url     : https://prove2.me/theorems/f76c60b6-8eb4-4593-b140-badccab0b2cc
-- title:
--   Cong: pm of two pow
-- statement:
--   The Cong construction uses the pm of two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L426-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/SumLogDivSqModPmOneLe.lean#L426-L436

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong

theorem Formalism.MainNotions.TwistedPlaces.Cong.pm_of_two_pow (a : ℕ) : ∀ (K : ℕ) (x : ℤ), Odd x →
    ((2:ℤ) ^ K ∣ x ^ (2 ^ a) - 1 ∨ (2:ℤ) ^ K ∣ x ^ (2 ^ a) + 1) →
    ((2:ℤ) ^ (K - a) ∣ x - 1 ∨ (2:ℤ) ^ (K - a) ∣ x + 1) := by sorry
