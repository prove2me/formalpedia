-- Prove2me | Theorems.hex_e7.hex_16.Thm_GroundTheory_PAdicHodge_TeichLift_smallPart_add_bigPart
-- name    : GroundTheory.PAdicHodge.TeichLift.smallPart_add_bigPart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:11:21.436286+00:00
-- url     : https://prove2.me/theorems/e716337d-17a6-4332-ad0f-9dd62cb3b70b
-- title:
--   Teich Lift: small Part add big Part
-- statement:
--   The Teich Lift construction uses the small Part add big Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L76-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L76-L77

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.smallPart_add_bigPart (θ : ℝ) (b : T.B) : T.smallPart θ b + T.bigPart θ b = b := by sorry
