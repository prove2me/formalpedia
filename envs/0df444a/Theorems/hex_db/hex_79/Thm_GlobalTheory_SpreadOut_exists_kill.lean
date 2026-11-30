-- Prove2me | Theorems.hex_db.hex_79.Thm_GlobalTheory_SpreadOut_exists_kill
-- name    : GlobalTheory.SpreadOut.exists_kill
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:03:31.99445+00:00
-- url     : https://prove2.me/theorems/db79b9d8-e6ca-44fc-b306-d1d663930f84
-- title:
--   Spread Out: exists kill
-- statement:
--   The Spread Out construction uses the exists kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNumDen.lean#L17-L39

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumDen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open GlobalTheory.SpreadOut

theorem GlobalTheory.SpreadOut.exists_kill {T : Type} [CommRing T] (p : Ideal T) [p.IsPrime] (f₀ : T)
    (z : Localization.Away f₀)
    (ι₀ : Localization.Away f₀ →ₐ[T] Localization.AtPrime p) (hz : ι₀ z = 0) :
    ∃ t : T, t ∉ p ∧ ∀ (B : Type) [CommRing B] [Algebra T B]
      (κ : Localization.Away f₀ →ₐ[T] B), IsUnit (algebraMap T B t) → κ z = 0 := by sorry
