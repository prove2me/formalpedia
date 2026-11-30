-- Prove2me | Theorems.hex_e4.hex_25.Thm_UpperTheory_V_PropA_helly
-- name    : UpperTheory.V.PropA.helly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:47.605698+00:00
-- url     : https://prove2.me/theorems/e425c87a-bf8e-5a7b-ad47-2f42c06bbcd6
-- title:
--   Prop A: helly
-- statement:
--   The Prop A construction uses the helly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/Helly.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AdditiveValuationNorms/Helly.lean#L6-L25

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_90.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_Helly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA

theorem UpperTheory.V.PropA.helly :
    ∀ (l : ℕ) [Fact l.Prime] (x : ℕ → ℤ_[l]) (r : ℕ → ℝ), (∀ a b, ‖x a - x b‖ ≤ max (r a) (r b)) →
      ∃ s : ℤ_[l], ∀ a, ‖s - x a‖ ≤ r a := by sorry
