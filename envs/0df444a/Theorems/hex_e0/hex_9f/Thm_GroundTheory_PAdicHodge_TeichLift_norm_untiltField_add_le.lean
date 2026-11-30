-- Prove2me | Theorems.hex_e0.hex_9f.Thm_GroundTheory_PAdicHodge_TeichLift_norm_untiltField_add_le
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_untiltField_add_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:11:13.122288+00:00
-- url     : https://prove2.me/theorems/e09faec1-df04-5c84-a0bf-79041da10f87
-- title:
--   Teich Lift: norm untilt Field add le
-- statement:
--   The Teich Lift construction uses the norm untilt Field add le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUntilt.lean#L895-L896
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUntilt.lean#L895-L896

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int}
variable (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.norm_untiltField_add_le (x y : T.UntiltField hξ) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by sorry
