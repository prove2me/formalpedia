-- Prove2me | Theorems.hex_f2.hex_52.Thm_P2M_GroundTheory_ProfCoh_cochainsComplex__cochainsMapAlong_apply_8668335f9481
-- name    : P2M_GroundTheory_ProfCoh_cochainsComplex__cochainsMapAlong_apply_8668335f9481
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:22:35.624994+00:00
-- url     : https://prove2.me/theorems/f252633f-e230-566f-b096-1fc592ce944a
-- title:
--   P2 M Ground Theory Prof Coh cochains Complex  cochains Map Along apply 8668335f9481: P2 M Ground Theory Prof Coh cochains Complex  cochains Map Along apply 8668335f9481
-- statement:
--   The P2 M Ground Theory Prof Coh cochains Complex  cochains Map Along apply 8668335f9481 construction uses the P2 M Ground Theory Prof Coh cochains Complex  cochains Map Along apply 8668335f9481 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CohomologyFunctoriality.lean#L81-L84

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

theorem P2M_GroundTheory_ProfCoh_cochainsComplex__cochainsMapAlong_apply_8668335f9481 (n : ℕ) (x : (cochainsComplex A).X n) :
    ((cochainsComplexι B).f n).hom (((cochainsMapAlong φ hφ f).f n).hom x) =
      fun h => f.hom (((cochainsComplexι A).f n).hom x (⇑φ ∘ h)) := by sorry

alias «GroundTheory».«ProfCoh».«cochainsComplexι_cochainsMapAlong_apply» := P2M_GroundTheory_ProfCoh_cochainsComplex__cochainsMapAlong_apply_8668335f9481
