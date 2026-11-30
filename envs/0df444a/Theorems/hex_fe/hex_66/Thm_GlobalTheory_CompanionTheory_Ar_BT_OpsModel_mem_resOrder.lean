-- Prove2me | Theorems.hex_fe.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_mem_resOrder
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mem_resOrder
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:15:11.747414+00:00
-- url     : https://prove2.me/theorems/fe66f509-feba-53ab-a3dd-9c5a19de9562
-- title:
--   Ops Model: mem res Order
-- statement:
--   The Ops Model construction uses the mem res Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L15-L16

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]

theorem GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mem_resOrder (ι : H →* T) (A : Subalgebra R (T → R)) (g : H → R) :
    g ∈ resOrder ι A ↔ ∃ f ∈ A, (fun h => f (ι h)) = g := by sorry
