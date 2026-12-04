-- Prove2me | Theorems.hex_f5.hex_d4.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits
-- name    : GroundTheory.ProfCoh.subsingleton_cohomology_one_galUnits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T07:46:41.184163+00:00
-- url     : https://prove2.me/theorems/f5d47a35-3731-596a-9ed0-4332b27a26e1
-- title:
--   Prof Coh: subsingleton cohomology one gal Units
-- statement:
--   The Prof Coh construction uses the subsingleton cohomology one gal Units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L155-L156

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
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
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.subsingleton_cohomology_one_galUnits : Subsingleton (cohomology (galUnits.{u} K L) 1) := by sorry
