-- Prove2me | Theorems.hex_f7.hex_a3.Thm_P2M_GroundTheory_ProfCoh_cohomologyRes___2f72c55fde18
-- name    : P2M_GroundTheory_ProfCoh_cohomologyRes___2f72c55fde18
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:03.520378+00:00
-- url     : https://prove2.me/theorems/f7a38243-f5b5-5bc8-8655-f5074fb0fc03
-- title:
--   P2 M Ground Theory Prof Coh cohomology Res   2f72c55fde18: P2 M Ground Theory Prof Coh cohomology Res   2f72c55fde18
-- statement:
--   The P2 M Ground Theory Prof Coh cohomology Res   2f72c55fde18 construction uses the P2 M Ground Theory Prof Coh cohomology Res   2f72c55fde18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L30-L35

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]

theorem P2M_GroundTheory_ProfCoh_cohomologyRes___2f72c55fde18 (y : cocycles A 1) :
    (cohomologyRes A N 1).hom ((cohomologyπ A 1).hom y) = (cohomologyπ _ 1).hom
      ((cocyclesMapAlong N.subtype (continuous_subgroup_subtype N) (𝟙 _) 1).hom y) := by sorry

alias «GroundTheory».«ProfCoh».«cohomologyRes_π» := P2M_GroundTheory_ProfCoh_cohomologyRes___2f72c55fde18
