-- Prove2me | Theorems.hex_e4.hex_cc.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_sub_one_coprime
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.val_pow_sub_one_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:08.664674+00:00
-- url     : https://prove2.me/theorems/e4cc6b64-5d23-420f-a1be-9794b038ff96
-- title:
--   LTE: val pow sub one coprime
-- statement:
--   The LTE construction uses the val pow sub one coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L81-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L81-L92

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.UnusedSlot80.LTE.val_pow_sub_one_coprime {p : ℕ} (hp : p.Prime) (hv : v (p : K) = 1) {x : K}
    (hy : 0 < v (x - 1)) {m : ℕ} (hm : ¬ p ∣ m) : v (x ^ m - 1) = v (x - 1) := by sorry
