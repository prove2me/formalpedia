-- Prove2me | Theorems.hex_f2.hex_b8.Thm_GroundTheory_PAdicHodge_TeichLift_eq_of_annNorm_sub
-- name    : GroundTheory.PAdicHodge.TeichLift.eq_of_annNorm_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:19:55.403155+00:00
-- url     : https://prove2.me/theorems/f2b84dc2-6049-5eff-a845-064abb9775fc
-- title:
--   Teich Lift: eq of ann Norm sub
-- statement:
--   The Teich Lift construction uses the eq of ann Norm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L263-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracAnn.lean#L263-L265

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

theorem GroundTheory.PAdicHodge.TeichLift.eq_of_annNorm_sub {x y : T.Ann ρ0 σ0} (hlo : T.annNorm ρ0 σ0 (annIn ρ0 σ0) (x - y) = 0)
    (hhi : T.annNorm ρ0 σ0 (annOut ρ0 σ0) (x - y) = 0) : x = y := by sorry
