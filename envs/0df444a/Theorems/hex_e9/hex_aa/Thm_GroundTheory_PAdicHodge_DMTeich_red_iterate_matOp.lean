-- Prove2me | Theorems.hex_e9.hex_aa.Thm_GroundTheory_PAdicHodge_DMTeich_red_iterate_matOp
-- name    : GroundTheory.PAdicHodge.DMTeich.red_iterate_matOp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:18:49.227743+00:00
-- url     : https://prove2.me/theorems/e9aa840e-252f-5111-b084-fa08f3b22679
-- title:
--   DMTeich: red iterate mat Op
-- statement:
--   The DMTeich construction uses the red iterate mat Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L545-L550
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L545-L550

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

theorem GroundTheory.PAdicHodge.DMTeich.red_iterate_matOp (A : Matrix ι ι Γ) {τ : Γ →+* Γ}
    (hτ : ∀ y, T.red (τ y) = T.red y ^ p ^ e) (x : ι → Γ) (N : ℕ) :
    redV T ((⇑(matOp A τ))^[N] x) = (⇑(resOp T A e))^[N] (redV T x) := by sorry
