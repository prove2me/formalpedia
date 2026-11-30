-- Prove2me | Theorems.hex_f7.hex_e0.Thm_GroundTheory_PAdicHodge_DMTeich_resOp_smul
-- name    : GroundTheory.PAdicHodge.DMTeich.resOp_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:14:02.159955+00:00
-- url     : https://prove2.me/theorems/f7e004c3-f073-5985-b85d-3b8e8172c7a1
-- title:
--   DMTeich: res Op smul
-- statement:
--   The DMTeich construction uses the res Op smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L531-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L531-L536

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
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {ι : Type*}
variable [Fintype ι]
variable {e : ℕ}

theorem GroundTheory.PAdicHodge.DMTeich.resOp_smul (A : Matrix ι ι Γ) (c : L) (x : ι → L) :
    resOp T A e (c • x) = c ^ p ^ e • resOp T A e x := by sorry
