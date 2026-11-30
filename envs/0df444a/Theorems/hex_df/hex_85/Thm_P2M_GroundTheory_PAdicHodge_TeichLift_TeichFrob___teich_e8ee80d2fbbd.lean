-- Prove2me | Theorems.hex_df.hex_85.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___teich_e8ee80d2fbbd
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___teich_e8ee80d2fbbd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:56:31.852733+00:00
-- url     : https://prove2.me/theorems/df85a3e3-a0d3-438b-abb9-ed0bab35ab8d
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   teich e8ee80d2fbbd: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   teich e8ee80d2fbbd
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   teich e8ee80d2fbbd construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob   teich e8ee80d2fbbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L304-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFrob.lean#L304-L306

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___teich_e8ee80d2fbbd (c : L) : F.φ (T.teich c) = T.teich (c ^ p ^ F.a) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«φ_teich» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___teich_e8ee80d2fbbd
