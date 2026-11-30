-- Prove2me | Theorems.hex_fa.hex_8b.Thm_GroundTheory_ProfCoh_isLocallyConstant_cocycleOneApplyG
-- name    : GroundTheory.ProfCoh.isLocallyConstant_cocycleOneApplyG
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:42:57.049587+00:00
-- url     : https://prove2.me/theorems/fa8b84f7-0626-59f9-bfd9-80bd94d2f75a
-- title:
--   Prof Coh: is Locally Constant cocycle One Apply G
-- statement:
--   The Prof Coh construction uses the is Locally Constant cocycle One Apply G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/FiveTerm.lean#L54-L56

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

theorem GroundTheory.ProfCoh.isLocallyConstant_cocycleOneApplyG (y : cocycles A 1) :
    IsLocallyConstant (cocycleOneApplyG A y) := by sorry
