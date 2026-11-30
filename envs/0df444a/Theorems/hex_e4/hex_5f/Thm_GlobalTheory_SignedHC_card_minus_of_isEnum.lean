-- Prove2me | Theorems.hex_e4.hex_5f.Thm_GlobalTheory_SignedHC_card_minus_of_isEnum
-- name    : GlobalTheory.SignedHC.card_minus_of_isEnum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:58:13.831517+00:00
-- url     : https://prove2.me/theorems/e45f28cd-37f1-5cc0-a5e1-ce91e271539f
-- title:
--   Signed HC: card minus of is Enum
-- statement:
--   The Signed HC construction uses the card minus of is Enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardMinusSignsHalfOfEven.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardMinusSignsHalfOfEven.lean#L10-L14

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMinusSignsHalfOfEven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC
open Finset

theorem GlobalTheory.SignedHC.card_minus_of_isEnum {n : ℕ} {S : Finset (ℚ × Bool)} {lam : Fin n → ℝ} {ε : Fin n → Bool} (h : IsEnum S lam ε) :
    (univ.filter fun a => ε a = false).card = nMinus S := by sorry
