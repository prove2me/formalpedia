-- Prove2me | Theorems.hex_ef.hex_99.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
-- name    : P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:09.758935+00:00
-- url     : https://prove2.me/theorems/ef996f53-8c61-5280-9bf1-f4a0cf9e42cd
-- title:
--   P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map 707e785ea34b: P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map 707e785ea34b
-- statement:
--   The P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map 707e785ea34b construction uses the P2 M Ground Theory Prof Coh cochain Of cocycle  cycles Map 707e785ea34b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Cocycles.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Cocycles.lean#L48-L51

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
variable {B : Rep.{u} k G} [IsDiscreteRep B]
omit [IsTopologicalGroup H]

theorem P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b (f : A ⟶ B) (x : _root_.GroundTheory.ProfCoh.cocycles A p) :
    cochainOf B (cocycleι B p (HomologicalComplex.cyclesMap (cochainsMap f) p x)) =
      fun g => f.hom (cochainOf A (cocycleι A p x) g) := by sorry

alias «GroundTheory».«ProfCoh».«cochainOf_cocycleι_cyclesMap» := P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
