-- Prove2me | Theorems.hex_dd.hex_09.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_toB_invSelf
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_invSelf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:41.971788+00:00
-- url     : https://prove2.me/theorems/dd09af1f-3355-4d5a-a631-aafbdaba0aa2
-- title:
--   Teich Frob: to B inv Self
-- statement:
--   The Teich Frob construction uses the to B inv Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L161-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L161-L171

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.toB_invSelf {v : Γ} (hv : F.u * v = 1) :
    F.toB (IsLocalization.Away.invSelf T.π) =
      IsLocalization.Away.invSelf T.π * algebraMap Γ T.B v := by sorry
