-- Prove2me | Theorems.hex_e4.hex_8d.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_comp
-- name    : GroundTheory.ProfCoh.cohomologyMapAlong_id_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:01.071682+00:00
-- url     : https://prove2.me/theorems/e48d9516-7762-5994-9138-b5929d4e13ac
-- title:
--   Prof Coh: cohomology Map Along id comp
-- statement:
--   The Prof Coh construction uses the cohomology Map Along id comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L153-L159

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

theorem GroundTheory.ProfCoh.cohomologyMapAlong_id_comp {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    [IsDiscreteRep C] (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    cohomologyMapAlong (MonoidHom.id G) continuous_id (f ≫ g) n =
      cohomologyMapAlong (MonoidHom.id G) continuous_id f n ≫
        cohomologyMapAlong (MonoidHom.id G) continuous_id g n := by sorry
