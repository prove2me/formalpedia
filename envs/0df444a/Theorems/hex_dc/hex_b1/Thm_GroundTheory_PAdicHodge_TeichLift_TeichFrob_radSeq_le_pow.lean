-- Prove2me | Theorems.hex_dc.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_radSeq_le_pow
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.radSeq_le_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:52:27.506949+00:00
-- url     : https://prove2.me/theorems/dcb1983f-c3e0-41d0-8186-a4028b4a7bc3
-- title:
--   Teich Frob: rad Seq le pow
-- statement:
--   The Teich Frob construction uses the rad Seq le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L221-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L221-L233

import Mathlib
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) {n : ℕ}

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.radSeq_le_pow (ha : 0 < F.a) (ρ : Set.Ioo (0 : ℝ) 1) (t : ℕ) :
    (F.radSeq ρ t : ℝ) ≤ (ρ : ℝ) ^ (t + 1) := by sorry
