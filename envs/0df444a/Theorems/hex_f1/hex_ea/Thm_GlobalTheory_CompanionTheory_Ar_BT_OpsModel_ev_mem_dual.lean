-- Prove2me | Theorems.hex_f1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_ev_mem_dual
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OpsModel.ev_mem_dual
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:12:05.182075+00:00
-- url     : https://prove2.me/theorems/f1ea6207-0808-54c6-8127-4e71161caa7b
-- title:
--   Ops Model: ev mem dual
-- statement:
--   The Ops Model construction uses the ev mem dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L47-L49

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

theorem GlobalTheory.CompanionTheory.Ar.BT.OpsModel.ev_mem_dual (A : Subalgebra R (T → R)) (t : T) :
    (fun χ : T →* Rˣ => ((χ t : Rˣ) : R)) ∈ dualOrder A := by sorry
