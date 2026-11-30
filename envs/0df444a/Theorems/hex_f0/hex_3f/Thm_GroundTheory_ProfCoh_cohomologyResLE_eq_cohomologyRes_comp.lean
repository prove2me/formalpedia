-- Prove2me | Theorems.hex_f0.hex_3f.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq_cohomologyRes_comp
-- name    : GroundTheory.ProfCoh.cohomologyResLE_eq_cohomologyRes_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:50:35.695594+00:00
-- url     : https://prove2.me/theorems/f03f6852-6cc6-5a95-a762-1d78845b0b51
-- title:
--   Prof Coh: cohomology Res LE eq cohomology Res comp
-- statement:
--   The Prof Coh construction uses the cohomology Res LE eq cohomology Res comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L136-L141

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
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
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {U V : Subgroup G} (h : V ≤ U)
variable (A : Rep.{u} k G)
variable [IsDiscreteRep A]

theorem GroundTheory.ProfCoh.cohomologyResLE_eq_cohomologyRes_comp (n : ℕ) :
    cohomologyResLE A h n = cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n := by sorry
