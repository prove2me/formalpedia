-- Prove2me | Theorems.hex_ed.hex_1b.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_quotientToInvariants_galAdd
-- name    : GroundTheory.ProfCoh.isZero_groupCohomology_quotientToInvariants_galAdd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:48:45.712164+00:00
-- url     : https://prove2.me/theorems/ed1b408f-a814-5236-ad10-1fe133d9e2f9
-- title:
--   Prof Coh: is Zero group Cohomology quotient To Invariants gal Add
-- statement:
--   The Prof Coh construction uses the is Zero group Cohomology quotient To Invariants gal Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GaloisCohomology/IsZeroGroupCohomologyQuotientToInvariantsGalAdd.lean#L59-L63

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

theorem GroundTheory.ProfCoh.isZero_groupCohomology_quotientToInvariants_galAdd (U : OpenNormalSubgroup Gal(L/K))
    {n : ℕ} (hn : n ≠ 0) :
    IsZero (groupCohomology ((galAdd K L).quotientToInvariants (U : Subgroup Gal(L/K))) n) := by sorry
