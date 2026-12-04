-- Prove2me | Theorems.hex_ee.hex_d9.Thm_GroundTheory_PAdicHodge_TeichLift_exists_point_dvd
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_point_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:15.982808+00:00
-- url     : https://prove2.me/theorems/eed9f4d3-7e93-5dc1-bab8-03e34c31401a
-- title:
--   Teich Lift: exists point dvd
-- statement:
--   The Teich Lift construction uses the exists point dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L588-L595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L588-L595

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
variable [IsAlgClosed L] [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.exists_point_dvd {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} (hx : x ≠ 0) {r : ℝ}
    (hr0 : 0 < r) (hrρ : r < ρ0) (hm : 1 ≤ T.mult x r) :
    ∃ (ξ : T.int) (hξ : T.IsPrimOne ξ), T.ptRad ξ = r ∧ ∃ y, x = T.ξExt ξ ρ0 * y := by sorry
