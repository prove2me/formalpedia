-- Prove2me | Theorems.hex_ec.hex_8f.Thm_GroundTheory_ProfCoh_quotPreimageInvHom_bijective
-- name    : GroundTheory.ProfCoh.quotPreimageInvHom_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:52:43.293444+00:00
-- url     : https://prove2.me/theorems/ec8fd9a1-bfea-5e4c-9644-ee97e2f7ee96
-- title:
--   Prof Coh: quot Preimage Inv Hom bijective
-- statement:
--   The Prof Coh construction uses the quot Preimage Inv Hom bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L234-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Quotient.lean#L234-L240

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
variable [TopologicalSpace G] [IsTopologicalGroup G] {U V : Subgroup G} [(V.subgroupOf U).Normal]
  (C : Rep.{u} k G) [IsDiscreteRep C]
omit [TopologicalSpace G] [IsTopologicalGroup G] [IsDiscreteRep C]

theorem GroundTheory.ProfCoh.quotPreimageInvHom_bijective (hVU : V ≤ U) (S : Subgroup (U ⧸ V.subgroupOf U)) :
    Function.Bijective (quotPreimageInvHom C hVU S).hom := by sorry
