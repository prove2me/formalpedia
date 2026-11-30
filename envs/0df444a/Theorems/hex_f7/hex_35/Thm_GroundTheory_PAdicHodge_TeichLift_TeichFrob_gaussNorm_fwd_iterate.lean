-- Prove2me | Theorems.hex_f7.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_fwd_iterate
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwd_iterate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:33:34.06937+00:00
-- url     : https://prove2.me/theorems/f735b972-6c57-4941-a5a6-826777cd0742
-- title:
--   Teich Frob: gauss Norm fwd iterate
-- statement:
--   The Teich Frob construction uses the gauss Norm fwd iterate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L171-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMForward.lean#L171-L197

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.gaussNorm_fwd_iterate (c : ℕ) {z : T.B}
    (hz : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB z) ρ) (k : ℕ) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ConvergesAt (T.coeffB ((F.fwd c)^[k] z)) ρ ∧
      gaussNorm (T.coeffB ((F.fwd c)^[k] z)) ρ =
        ρ ^ (-((c * k : ℕ) : ℤ)) * gaussNorm (T.coeffB ((⇑F.toB)^[k] z)) ρ := by sorry
