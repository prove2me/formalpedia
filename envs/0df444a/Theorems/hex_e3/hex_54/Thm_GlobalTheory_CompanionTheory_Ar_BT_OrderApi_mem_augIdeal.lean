-- Prove2me | Theorems.hex_e3.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_mem_augIdeal
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mem_augIdeal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:06.443536+00:00
-- url     : https://prove2.me/theorems/e3545397-aa96-45cd-be2b-96bc2ad6f8ef
-- title:
--   Order Api: mem aug Ideal
-- statement:
--   The Order Api construction uses the mem aug Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L62-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L62-L62

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
open GlobalTheory.CompanionTheory.Ar.BT.OrderApi

theorem GlobalTheory.CompanionTheory.Ar.BT.OrderApi.mem_augIdeal (A : Subalgebra R (T → R)) (f : A) : f ∈ augIdeal A ↔ (f : T → R) 1 = 0 := by sorry
