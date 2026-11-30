-- Prove2me | Theorems.hex_f0.hex_39.Thm_GroundTheory_ProfCoh_PreClassFormation_resLE_eq_zero_iff
-- name    : GroundTheory.ProfCoh.PreClassFormation.resLE_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:54:01.204588+00:00
-- url     : https://prove2.me/theorems/f039d0b5-1503-51b4-bd5e-26798e440d0d
-- title:
--   Pre Class Formation: res LE eq zero iff
-- statement:
--   The Pre Class Formation construction uses the res LE eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/IsIsoCohomologyMapAlongResSubgroupOfHom.lean#L195-L200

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
open GroundTheory.ProfCoh.PreClassFormation
variable {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)

theorem GroundTheory.ProfCoh.PreClassFormation.resLE_eq_zero_iff {U V : OpenSubgroup G} (h : V ≤ U) (hV : Function.Injective (F.inv V))
    (x : H2Open C U) :
    (cohomologyResLE C (show (V : Subgroup G) ≤ U from h) 2).hom x = 0 ↔
      (V : Subgroup G).relIndex U • F.inv U x = 0 := by sorry
