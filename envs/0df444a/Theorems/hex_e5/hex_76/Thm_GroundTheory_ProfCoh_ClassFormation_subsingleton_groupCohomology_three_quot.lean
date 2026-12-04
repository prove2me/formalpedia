-- Prove2me | Theorems.hex_e5.hex_76.Thm_GroundTheory_ProfCoh_ClassFormation_subsingleton_groupCohomology_three_quot
-- name    : GroundTheory.ProfCoh.ClassFormation.subsingleton_groupCohomology_three_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:48:53.155225+00:00
-- url     : https://prove2.me/theorems/e5769f08-46eb-5d79-9a75-f33ed12393c2
-- title:
--   Class Formation: subsingleton group Cohomology three quot
-- statement:
--   The Class Formation construction uses the subsingleton group Cohomology three quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/FiniteVanishing/FormationThree.lean#L30-L42

import Mathlib
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_c3.hex_80.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_TateThree
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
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
open CategoryTheory Limits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
variable {C : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep C] (F : ClassFormation C)
include F

theorem GroundTheory.ProfCoh.ClassFormation.subsingleton_groupCohomology_three_quot (U : OpenSubgroup G)
    (N : Subgroup (U : Subgroup G)) [N.Normal] (hN : IsOpen (N : Set (U : Subgroup G))) :
    Subsingleton (groupCohomology
      ((Rep.res (U : Subgroup G).subtype C).quotientToInvariants N) 3) := by sorry
