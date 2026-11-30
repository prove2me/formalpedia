-- Prove2me | Theorems.hex_e5.hex_b9.Thm_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red_eq_zero_iff
-- name    : GroundTheory.PAdicHodge.DMTeich.FixedUnif.red_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:21:52.072878+00:00
-- url     : https://prove2.me/theorems/e5b950d8-a718-5480-b3db-c614c567a1cc
-- title:
--   Fixed Unif: red eq zero iff
-- statement:
--   The Fixed Unif construction uses the red eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L96-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L96-L103

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.DMTeich.FixedUnif
variable {F : T.TeichFrob} (U : FixedUnif F)

theorem GroundTheory.PAdicHodge.DMTeich.FixedUnif.red_eq_zero_iff {x : Γ} : T.red x = 0 ↔ ∃ y, x = U.ϖ0 * y := by sorry
