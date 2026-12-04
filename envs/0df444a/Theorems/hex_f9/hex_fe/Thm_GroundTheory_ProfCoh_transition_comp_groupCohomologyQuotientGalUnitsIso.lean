-- Prove2me | Theorems.hex_f9.hex_fe.Thm_GroundTheory_ProfCoh_transition_comp_groupCohomologyQuotientGalUnitsIso
-- name    : GroundTheory.ProfCoh.transition_comp_groupCohomologyQuotientGalUnitsIso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:54.095151+00:00
-- url     : https://prove2.me/theorems/f9feda55-af53-5364-aefc-00aaa5ff7c08
-- title:
--   Prof Coh: transition comp group Cohomology Quotient Gal Units Iso
-- statement:
--   The Prof Coh construction uses the transition comp group Cohomology Quotient Gal Units Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L174-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/BrauerInflation.lean#L174-L195

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

theorem GroundTheory.ProfCoh.transition_comp_groupCohomologyQuotientGalUnitsIso {U V : OpenNormalSubgroup Gal(L/K)}
    (h : V ≤ U) (n : ℕ) :
    transition (galUnits.{u} K L) h n ≫ (groupCohomologyQuotientGalUnitsIso V n).hom =
      (groupCohomologyQuotientGalUnitsIso U n).hom ≫
        unitsInflationOfLE (fixedField_le_of_le h) n := by sorry
