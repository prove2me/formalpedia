-- Prove2me | Theorems.hex_f5.hex_07.Thm_GroundTheory_ProfCoh_subtype_comp_infiniteProjAboveRep
-- name    : GroundTheory.ProfCoh.subtype_comp_infiniteProjAboveRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:01:44.348564+00:00
-- url     : https://prove2.me/theorems/f507ca78-9499-531d-bcc8-ea7f92300b5c
-- title:
--   Prof Coh: subtype comp infinite Proj Above Rep
-- statement:
--   The Prof Coh construction uses the subtype comp infinite Proj Above Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L185-L187

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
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
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.ProfCoh.subtype_comp_infiniteProjAboveRep (v : InfinitePlace K) :
    Rep.subtype _ _ _ ≫ infiniteProjAboveRep v = sProj (L := L) S (.inl v) := by sorry
