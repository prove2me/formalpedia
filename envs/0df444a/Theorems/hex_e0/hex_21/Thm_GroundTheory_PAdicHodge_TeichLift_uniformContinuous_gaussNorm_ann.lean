-- Prove2me | Theorems.hex_e0.hex_21.Thm_GroundTheory_PAdicHodge_TeichLift_uniformContinuous_gaussNorm_ann
-- name    : GroundTheory.PAdicHodge.TeichLift.uniformContinuous_gaussNorm_ann
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:19:54.409397+00:00
-- url     : https://prove2.me/theorems/e021b313-a23e-59c5-aa3d-bc7d672cae41
-- title:
--   Teich Lift: uniform Continuous gauss Norm ann
-- statement:
--   The Teich Lift construction uses the uniform Continuous gauss Norm ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L147-L151

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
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
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}

theorem GroundTheory.PAdicHodge.TeichLift.uniformContinuous_gaussNorm_ann (r : AnnRad ρ0 σ0) :
    UniformContinuous (fun b : T.AnnCore ρ0 σ0 => gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r) := by sorry
