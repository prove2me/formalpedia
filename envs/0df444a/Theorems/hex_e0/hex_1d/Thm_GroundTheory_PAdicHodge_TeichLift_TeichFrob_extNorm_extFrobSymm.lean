-- Prove2me | Theorems.hex_e0.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extNorm_extFrobSymm
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_extFrobSymm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:38.91313+00:00
-- url     : https://prove2.me/theorems/e01d9fec-78ab-5387-abdf-51a9b3cb0dbf
-- title:
--   Teich Frob: ext Norm ext Frob Symm
-- statement:
--   The Teich Frob construction uses the ext Norm ext Frob Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L394-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L394-L407

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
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
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.extNorm_extFrobSymm (τ : Set.Ioo (0 : ℝ) 1) (r : Set.Ioc (0 : ℝ) (F.rootRadius τ))
    (x : T.RobbaExt τ) :
    T.extNorm (F.rootRadius τ) r (F.extFrobSymm τ x) ^ p ^ F.a = T.extNorm τ (F.powRadRoot r) x := by sorry
