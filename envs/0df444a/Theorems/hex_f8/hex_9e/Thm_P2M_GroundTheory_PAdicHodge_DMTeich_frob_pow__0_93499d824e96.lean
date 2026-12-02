-- Prove2me | Theorems.hex_f8.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_frob_pow__0_93499d824e96
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_frob_pow__0_93499d824e96
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:37:38.940494+00:00
-- url     : https://prove2.me/theorems/f89ed8c8-5453-5cf4-912e-a8d56b2350a5
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich frob pow  0 93499d824e96: P2 M Ground Theory PAdic Hodge DMTeich frob pow  0 93499d824e96
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich frob pow  0 93499d824e96 construction uses the P2 M Ground Theory PAdic Hodge DMTeich frob pow  0 93499d824e96 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L631-L636
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L631-L636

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
variable {H : Type*} [AddCommGroup H] [Module T.B H]

theorem P2M_GroundTheory_PAdicHodge_DMTeich_frob_pow__0_93499d824e96 (e : ℕ) : ((F.φ : Γ →+* Γ) ^ e) U.ϖ0 = U.ϖ0 := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«frob_pow_ϖ0» := P2M_GroundTheory_PAdicHodge_DMTeich_frob_pow__0_93499d824e96
