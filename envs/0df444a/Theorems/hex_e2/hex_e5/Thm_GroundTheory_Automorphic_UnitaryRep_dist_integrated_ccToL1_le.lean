-- Prove2me | Theorems.hex_e2.hex_e5.Thm_GroundTheory_Automorphic_UnitaryRep_dist_integrated_ccToL1_le
-- name    : GroundTheory.Automorphic.UnitaryRep.dist_integrated_ccToL1_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:01:30.585881+00:00
-- url     : https://prove2.me/theorems/e2e5e41c-793a-5d8a-af36-e6a5a521340f
-- title:
--   Unitary Rep: dist integrated cc To L1 le
-- statement:
--   The Unitary Rep construction uses the dist integrated cc To L1 le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L19-L36

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GroundTheory.Automorphic.UnitaryRep.dist_integrated_ccToL1_le (π : UnitaryRep G H) (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (f f' : CompactlySupportedContinuousMap G ℂ) :
    dist (π.integrated ν (UnitaryRep.ccToL1 ν f)) (π.integrated ν (UnitaryRep.ccToL1 ν f')) ≤
      ∫ x, ‖f x - f' x‖ ∂ν := by sorry
