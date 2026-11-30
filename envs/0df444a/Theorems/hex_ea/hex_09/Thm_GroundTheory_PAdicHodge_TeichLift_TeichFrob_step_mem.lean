-- Prove2me | Theorems.hex_ea.hex_09.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_step_mem
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.step_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:03.569293+00:00
-- url     : https://prove2.me/theorems/ea09b208-ae93-5b15-9997-f61ca663fe20
-- title:
--   Teich Frob: step mem
-- statement:
--   The Teich Frob construction uses the step mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L129-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMRankOne.lean#L129-L143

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.step_mem {w y : Γ} {n : ℕ} (hy : F.φ y - w * y ∈ Ideal.span {T.π ^ n}) {t : L}
    (ht : T.red F.u ^ n * t ^ p ^ F.a - T.red w * t + T.coeff (F.φ y - w * y) n = 0) :
    F.φ (y + T.π ^ n * T.teich t) - w * (y + T.π ^ n * T.teich t) ∈
      Ideal.span {T.π ^ (n + 1)} := by sorry
