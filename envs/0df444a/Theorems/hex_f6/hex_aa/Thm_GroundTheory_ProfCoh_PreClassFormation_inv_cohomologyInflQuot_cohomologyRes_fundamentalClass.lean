-- Prove2me | Theorems.hex_f6.hex_aa.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyInflQuot_cohomologyRes_fundamentalClass
-- name    : GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyInflQuot_cohomologyRes_fundamentalClass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:51:23.272396+00:00
-- url     : https://prove2.me/theorems/f6aa467e-05a1-5e2d-bf46-cd85acc57980
-- title:
--   Pre Class Formation: inv cohomology Infl Quot cohomology Res fundamental Class
-- statement:
--   The Pre Class Formation construction uses the inv cohomology Infl Quot cohomology Res fundamental Class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L185-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/ClassFormations/Finite.lean#L185-L201

import Mathlib
import Definitions.hex_5a.hex_85.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Quotient
import Definitions.hex_f0.hex_6e.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_Functoriality
import Definitions.hex_52.hex_94.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Higher
import Definitions.hex_30.hex_b5.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Finite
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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] [TotallyDisconnectedSpace G]
  {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U) [((V : Subgroup G).subgroupOf U).Normal]
include F
variable (S : Subgroup (U ⧸ (V : Subgroup G).subgroupOf U))
include hVU

theorem GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyInflQuot_cohomologyRes_fundamentalClass
    (hVinj : Function.Injective (F.inv V))
    (hex : ∃ x : H2Open C U, F.inv U x = QZ.mk (1 / ((V : Subgroup G).relIndex U : ℚ))) :
    F.inv (quotPreimageOpen hVU S) ((cohomologyInflQuot C S 2).hom
        ((cohomologyRes ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants
          ((V : Subgroup G).subgroupOf U)) S 2).hom (F.fundamentalClass U V))) =
      QZ.mk (1 / ((V : Subgroup G).relIndex (quotPreimageOpen hVU S : Subgroup G) : ℚ)) := by sorry
