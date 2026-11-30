-- Prove2me | Theorems.hex_e9.hex_41.Thm_GroundTheory_PAdicHodge_TeichLift_ptE_neg
-- name    : GroundTheory.PAdicHodge.TeichLift.ptE_neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:47:24.139172+00:00
-- url     : https://prove2.me/theorems/e941049a-6a6a-5c5e-8eb1-d5da9f486ba3
-- title:
--   Teich Lift: pt E neg
-- statement:
--   The Teich Lift construction uses the pt E neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L594-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointEval.lean#L594-L599

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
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
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.ptE_neg {X : Γ} (hX : ConvergesAt (T.zcoeff X) (T.ptRad ξ)) :
    T.ptE hξ (-X) = -T.ptE hξ X := by sorry
