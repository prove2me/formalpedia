-- Prove2me | Theorems.hex_f7.hex_ab.Thm_P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d
-- name    : P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:09.709136+00:00
-- url     : https://prove2.me/theorems/f7ab7e14-3056-5937-bc7f-495bf1bb3e63
-- title:
--   P2 M Ground Theory Prof Coh cohomology  cohomology Map Along 3e9475dce34d: P2 M Ground Theory Prof Coh cohomology  cohomology Map Along 3e9475dce34d
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology  cohomology Map Along 3e9475dce34d construction uses the P2 M Ground Theory Prof Coh cohomology  cohomology Map Along 3e9475dce34d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L134-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L134-L136

import Mathlib
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
  (φ : H →* G) (hφ : Continuous φ) (f : Rep.res φ A ⟶ B)

theorem P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d (n : ℕ) :
    cohomologyπ A n ≫ cohomologyMapAlong φ hφ f n = cocyclesMapAlong φ hφ f n ≫ cohomologyπ B n := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyπ_cohomologyMapAlong» := P2M_GroundTheory_ProfCoh_cohomology__cohomologyMapAlong_3e9475dce34d
