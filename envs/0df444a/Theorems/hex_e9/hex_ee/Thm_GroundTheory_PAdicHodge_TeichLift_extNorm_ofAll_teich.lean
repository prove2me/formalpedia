-- Prove2me | Theorems.hex_e9.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll_teich
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_ofAll_teich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:25:25.069055+00:00
-- url     : https://prove2.me/theorems/e9ee8e0c-338a-5946-89e4-cc9214e2762e
-- title:
--   Teich Lift: ext Norm of All teich
-- statement:
--   The Teich Lift construction uses the ext Norm of All teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigen.lean#L21-L24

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

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_ofAll_teich {σ : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) σ) (c : L) :
    T.extNorm σ ρ (T.ofAll _ (convAll_algebraMap_teich c) σ) = ‖c‖ := by sorry
