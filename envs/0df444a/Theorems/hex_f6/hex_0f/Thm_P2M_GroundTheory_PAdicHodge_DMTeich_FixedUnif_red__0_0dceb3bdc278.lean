-- Prove2me | Theorems.hex_f6.hex_0f.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red__0_0dceb3bdc278
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red__0_0dceb3bdc278
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:15:25.580278+00:00
-- url     : https://prove2.me/theorems/f60f0292-aa14-59d4-ba46-2334b903c181
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif red  0 0dceb3bdc278: P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif red  0 0dceb3bdc278
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif red  0 0dceb3bdc278 construction uses the P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif red  0 0dceb3bdc278 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L94-L94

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

theorem P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red__0_0dceb3bdc278 : T.red U.ϖ0 = 0 := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«FixedUnif».«red_ϖ0» := P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red__0_0dceb3bdc278
