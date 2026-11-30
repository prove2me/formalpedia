-- Prove2me | Theorems.hex_e2.hex_86.Thm_GroundTheory_ProfCoh_isOpen_subgroupOf
-- name    : GroundTheory.ProfCoh.isOpen_subgroupOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:29:28.631058+00:00
-- url     : https://prove2.me/theorems/e286e803-9738-5c74-bec2-2ccb70554192
-- title:
--   Prof Coh: is Open subgroup Of
-- statement:
--   The Prof Coh construction uses the is Open subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L171-L173

import Mathlib
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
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
variable {k G : Type u} [CommRing k] [Group G]
variable (U V : Subgroup G) [(V.subgroupOf U).Normal]
variable {U V}
attribute [instance] normal_subgroupOf_quotPreimage
variable [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.isOpen_subgroupOf {V : Subgroup G} (hV : IsOpen (V : Set G)) (W : Subgroup G) :
    IsOpen (V.subgroupOf W : Set W) := by sorry
