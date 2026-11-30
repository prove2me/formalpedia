-- Prove2me | Theorems.hex_dd.hex_0d.Thm_GroundTheory_ProfCoh_iCycles_cocycleOf
-- name    : GroundTheory.ProfCoh.iCycles_cocycleOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:54.517262+00:00
-- url     : https://prove2.me/theorems/dd0d5249-83de-5919-a987-bcec82e51964
-- title:
--   Prof Coh: i Cycles cocycle Of
-- statement:
--   The Prof Coh construction uses the i Cycles cocycle Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L179-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean#L179-L182

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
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
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {B : Rep.{u} k H}
  [IsDiscreteRep B]

theorem GroundTheory.ProfCoh.iCycles_cocycleOf (n : ℕ) (v : locallyConstantCochains B n)
    (hv : ((cochainsComplex B).d n (n + 1)).hom v = 0) :
    ((cochainsComplex B).iCycles n).hom (cocycleOf n v hv) = v := by sorry
