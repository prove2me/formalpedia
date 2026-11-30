-- Prove2me | Theorems.hex_fa.hex_ef.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif__0_pow_mul_cancel_b48d8d0327c9
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif__0_pow_mul_cancel_b48d8d0327c9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:15.754498+00:00
-- url     : https://prove2.me/theorems/faefffb7-81e3-567b-9de5-802f70da8f1a
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif  0 pow mul cancel b48d8d0327c9: P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif  0 pow mul cancel b48d8d0327c9
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif  0 pow mul cancel b48d8d0327c9 construction uses the P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif  0 pow mul cancel b48d8d0327c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L119-L125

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

theorem P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif__0_pow_mul_cancel_b48d8d0327c9 {n : ℕ} {x y : Γ} (h : U.ϖ0 ^ n * x = U.ϖ0 ^ n * y) : x = y := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«FixedUnif».«ϖ0_pow_mul_cancel» := P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif__0_pow_mul_cancel_b48d8d0327c9
