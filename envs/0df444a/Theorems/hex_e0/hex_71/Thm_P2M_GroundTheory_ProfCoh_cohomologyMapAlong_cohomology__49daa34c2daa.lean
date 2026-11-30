-- Prove2me | Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
-- name    : P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:43.632647+00:00
-- url     : https://prove2.me/theorems/e0716c69-75d8-41fe-a233-897dc65392bc
-- title:
--   P2 M Ground Theory Prof Coh cohomology Map Along cohomology  49daa34c2daa: P2 M Ground Theory Prof Coh cohomology Map Along cohomology  49daa34c2daa
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Map Along cohomology  49daa34c2daa construction uses the P2 M Ground Theory Prof Coh cohomology Map Along cohomology  49daa34c2daa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Cocycles.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Cocycles.lean#L73-L76

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_5e.hex_33.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_Naturality
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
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
open CategoryTheory MonoidalCategory groupCohomology
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A : Rep.{u} k G} [IsDiscreteRep A] {p : ℕ}
variable {B : Rep.{u} k H} [IsDiscreteRep B] (φ : H →* G) (hφ : Continuous φ)
  (f : Rep.res φ A ⟶ B)

theorem P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa (x : _root_.GroundTheory.ProfCoh.cocycles A p) :
    cohomologyMapAlong φ hφ f p (cohomologyπ A p x) =
      cohomologyπ B p (cocyclesMapAlong φ hφ f p x) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyMapAlong_cohomologyπ» := P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
