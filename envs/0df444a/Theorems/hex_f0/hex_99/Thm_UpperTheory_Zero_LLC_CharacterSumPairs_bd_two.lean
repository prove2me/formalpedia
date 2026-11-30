-- Prove2me | Theorems.hex_f0.hex_99.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_bd_two
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.bd_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:43.89866+00:00
-- url     : https://prove2.me/theorems/f0993c00-33c0-54d0-87a6-5c331ccaeb3b
-- title:
--   Character Sum Pairs: bd two
-- statement:
--   The Character Sum Pairs construction uses the bd two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinNum.lean#L81-L81

import Mathlib
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs

theorem UpperTheory.Zero.LLC.CharacterSumPairs.bd_two (g : ℕ) : bd g 2 = g - 1 := by sorry
