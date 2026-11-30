-- Prove2me | Theorems.hex_dc.hex_a5.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_span__0_pow_9efc9004656e
-- name    : P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_span__0_pow_9efc9004656e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:39:21.19629+00:00
-- url     : https://prove2.me/theorems/dca5055b-4840-4f3a-ba2a-5a17df173678
-- title:
--   P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif span  0 pow 9efc9004656e: P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif span  0 pow 9efc9004656e
-- statement:
--   The P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif span  0 pow 9efc9004656e construction uses the P2 M Ground Theory PAdic Hodge DMTeich Fixed Unif span  0 pow 9efc9004656e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L90-L92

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

theorem P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_span__0_pow_9efc9004656e (n : ℕ) : Ideal.span {U.ϖ0 ^ n} = Ideal.span {T.π ^ n} := by sorry

alias «GroundTheory».«PAdicHodge».«DMTeich».«FixedUnif».«span_ϖ0_pow» := P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_span__0_pow_9efc9004656e
