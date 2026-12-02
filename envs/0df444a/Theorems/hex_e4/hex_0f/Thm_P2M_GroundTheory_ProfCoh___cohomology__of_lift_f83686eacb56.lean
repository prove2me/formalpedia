-- Prove2me | Theorems.hex_e4.hex_0f.Thm_P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56
-- name    : P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:13.263764+00:00
-- url     : https://prove2.me/theorems/e40fe3b4-2209-53aa-901c-00b592f9e82e
-- title:
--   P2 M Ground Theory Prof Coh   cohomology  of lift f83686eacb56: P2 M Ground Theory Prof Coh   cohomology  of lift f83686eacb56
-- statement:
--   The P2 M Ground Theory Prof Coh   cohomology  of lift f83686eacb56 construction uses the P2 M Ground Theory Prof Coh   cohomology  of lift f83686eacb56 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/ExistsCocycleMapFEqD.lean#L32-L55

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_ca.hex_ec.Def_GroundTheory_ProfiniteCohomology_CupProducts_ExistsCocycleMapFEqD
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂]
  [IsDiscreteRep S.X₃]

theorem P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56 (hS : S.ShortExact) {i j : ℕ} (hij : i + 1 = j)
    (x₃ : _root_.GroundTheory.ProfCoh.cocycles S.X₃ i) (x₂ : (cochainsComplex S.X₂).X i)
    (hx₂ : (cochainsMap S.g).f i x₂ = cocycleι S.X₃ i x₃) (x₁ : _root_.GroundTheory.ProfCoh.cocycles S.X₁ j)
    (hx₁ : (cochainsMap S.f).f j (cocycleι S.X₁ j x₁) =
      (cochainsComplex S.X₂).d i j x₂) :
    δ hS i j hij (cohomologyπ S.X₃ i x₃) = cohomologyπ S.X₁ j x₁ := by sorry

alias «GroundTheory».«ProfCoh».«δ_cohomologyπ_of_lift» := P2M_GroundTheory_ProfCoh___cohomology__of_lift_f83686eacb56
