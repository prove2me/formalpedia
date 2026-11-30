-- Prove2me | Theorems.hex_ec.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approx_eq_finSum
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.approx_eq_finSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:31:20.273465+00:00
-- url     : https://prove2.me/theorems/ec0abd54-ccb9-4ded-8125-1befffb78b8c
-- title:
--   Teich Frob: approx eq fin Sum
-- statement:
--   The Teich Frob construction uses the approx eq fin Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L153-L157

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
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.approx_eq_finSum (w : Γ) (r : ℕ → L → L) (n : ℕ) :
    F.approx w r n = T.finSum (F.approxCoeff w r) n := by sorry
