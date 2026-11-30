-- Prove2me | Theorems.hex_e5.hex_e5.Thm_GroundTheory_PAdicHodge_Laurent_convergesAt_of_norm_le_one
-- name    : GroundTheory.PAdicHodge.Laurent.convergesAt_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:51:49.588213+00:00
-- url     : https://prove2.me/theorems/e5e5b3e8-7992-44d8-b349-d75667032eed
-- title:
--   Laurent: converges At of norm le one
-- statement:
--   The Laurent construction uses the converges At of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L128-L144

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent

theorem GroundTheory.PAdicHodge.Laurent.convergesAt_of_norm_le_one {b : ℤ → K} {ρ : ℝ} (hsupp : ∀ n, n < 0 → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : ConvergesAt b ρ := by sorry
