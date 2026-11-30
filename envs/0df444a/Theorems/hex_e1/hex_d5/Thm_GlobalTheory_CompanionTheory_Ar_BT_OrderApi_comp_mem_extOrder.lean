-- Prove2me | Theorems.hex_e1.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_BT_OrderApi_comp_mem_extOrder
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OrderApi.comp_mem_extOrder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:39:42.99941+00:00
-- url     : https://prove2.me/theorems/e1d5f0b3-c43b-5d94-9eb7-ff1f5a0ed7ac
-- title:
--   Order Api: comp mem ext Order
-- statement:
--   The Order Api construction uses the comp mem ext Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/TranslateMemIndOrder.lean#L58-L60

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
omit [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.BT.OrderApi.comp_mem_extOrder {R' : Type} [CommRing R'] (φ : R →+* R') {A : Subalgebra R (T → R)} {f : T → R}
    (hf : f ∈ A) : (fun t => φ (f t)) ∈ extOrder φ A := by sorry
