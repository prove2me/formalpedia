-- Prove2me | Theorems.hex_df.hex_16.Thm_GroundTheory_PAdicHodge_TeichLift_lowIdx_le_highIdx
-- name    : GroundTheory.PAdicHodge.TeichLift.lowIdx_le_highIdx
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:58:27.845749+00:00
-- url     : https://prove2.me/theorems/df16bdbf-3798-5996-b1f9-ce8632df1520
-- title:
--   Teich Lift: low Idx le high Idx
-- statement:
--   The Teich Lift construction uses the low Idx le high Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L545-L558
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L545-L558

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.lowIdx_le_highIdx (x : T.RobbaExt ρ0) (ρ : ℝ) : T.lowIdx x ρ ≤ T.highIdx x ρ := by sorry
