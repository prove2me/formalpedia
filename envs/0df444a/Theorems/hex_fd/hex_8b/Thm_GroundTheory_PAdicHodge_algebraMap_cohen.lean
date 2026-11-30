-- Prove2me | Theorems.hex_fd.hex_8b.Thm_GroundTheory_PAdicHodge_algebraMap_cohen
-- name    : GroundTheory.PAdicHodge.algebraMap_cohen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:02.552253+00:00
-- url     : https://prove2.me/theorems/fd8bba35-357b-53c2-8f14-e330be26e3b4
-- title:
--   PAdic Hodge: algebra Map cohen
-- statement:
--   The PAdic Hodge construction uses the algebra Map cohen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L433-L434
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L433-L434

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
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
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]

theorem GroundTheory.PAdicHodge.algebraMap_cohen :
    algebraMap (WittVector p (ResidueField (normInteger K))) (normInteger K) = cohenMap K p := by sorry
