-- Prove2me | Theorems.hex_f2.hex_37.Thm_P2M_GroundTheory_ProfCoh_cochainsMapAlong_comp_cochainsComplex__7ee4226fdf6b
-- name    : P2M_GroundTheory_ProfCoh_cochainsMapAlong_comp_cochainsComplex__7ee4226fdf6b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:34:35.128589+00:00
-- url     : https://prove2.me/theorems/f2379f02-ae4f-54e4-99da-82d1aab0a399
-- title:
--   P2 M Ground Theory Prof Coh cochains Map Along comp cochains Complex  7ee4226fdf6b: P2 M Ground Theory Prof Coh cochains Map Along comp cochains Complex  7ee4226fdf6b
-- statement:
--   The P2 M Ground Theory Prof Coh cochains Map Along comp cochains Complex  7ee4226fdf6b construction uses the P2 M Ground Theory Prof Coh cochains Map Along comp cochains Complex  7ee4226fdf6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L87-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L87-L91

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

theorem P2M_GroundTheory_ProfCoh_cochainsMapAlong_comp_cochainsComplex__7ee4226fdf6b :
    cochainsMapAlong φ hφ f ≫ cochainsComplexι B =
      cochainsComplexι A ≫ groupCohomology.cochainsMap φ f := by sorry

alias «GroundTheory».«ProfCoh».«cochainsMapAlong_comp_cochainsComplexι» := P2M_GroundTheory_ProfCoh_cochainsMapAlong_comp_cochainsComplex__7ee4226fdf6b
