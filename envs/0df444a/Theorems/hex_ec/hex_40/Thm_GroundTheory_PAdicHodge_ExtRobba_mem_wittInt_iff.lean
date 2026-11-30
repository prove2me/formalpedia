-- Prove2me | Theorems.hex_ec.hex_40.Thm_GroundTheory_PAdicHodge_ExtRobba_mem_wittInt_iff
-- name    : GroundTheory.PAdicHodge.ExtRobba.mem_wittInt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:04:51.00381+00:00
-- url     : https://prove2.me/theorems/ec40963d-5450-41b0-ba94-92cc959f557c
-- title:
--   Ext Robba: mem witt Int iff
-- statement:
--   The Ext Robba construction uses the mem witt Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L21-L29

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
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
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

theorem GroundTheory.PAdicHodge.ExtRobba.mem_wittInt_iff {w : WittVector p L} : w ∈ wittInt p ↔ ∀ n, ‖w.coeff n‖ ≤ 1 := by sorry
