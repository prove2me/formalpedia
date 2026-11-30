-- Prove2me | Theorems.hex_fd.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_res_res
-- name    : GroundTheory.PAdicHodge.TeichLift.res_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:07:44.944868+00:00
-- url     : https://prove2.me/theorems/fd08b6a2-7a5e-4399-b853-87dae76cabf4
-- title:
--   Teich Lift: res res
-- statement:
--   The Teich Lift construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaComplete.lean#L381-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaComplete.lean#L381-L385

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.res_res {ρ2 : Set.Ioo (0 : ℝ) 1} (h12 : (ρ1 : ℝ) ≤ ρ0) (h23 : (ρ2 : ℝ) ≤ ρ1)
    (x : T.RobbaExt ρ0) : T.res h23 (T.res h12 x) = T.res (h23.trans h12) x := by sorry
