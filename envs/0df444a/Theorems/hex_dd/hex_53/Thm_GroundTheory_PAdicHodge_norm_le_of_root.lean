-- Prove2me | Theorems.hex_dd.hex_53.Thm_GroundTheory_PAdicHodge_norm_le_of_root
-- name    : GroundTheory.PAdicHodge.norm_le_of_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:00.092968+00:00
-- url     : https://prove2.me/theorems/dd53a1fd-0dce-53ea-a31e-6d132fa3fedd
-- title:
--   PAdic Hodge: norm le of root
-- statement:
--   The PAdic Hodge construction uses the norm le of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L17-L37

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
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
open Polynomial Laurent Filter Topology
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]

theorem GroundTheory.PAdicHodge.norm_le_of_root {q : ℕ} (hq : 2 ≤ q) {c b e t : L} (hc : ‖c‖ = 1)
    (h : c * t ^ q - b * t + e = 0) {Y : ℝ} (hY : 0 ≤ Y) (he : ‖e‖ ≤ Y ^ q)
    (hb : ‖b‖ ≤ Y ^ (q - 1)) : ‖t‖ ≤ Y := by sorry
