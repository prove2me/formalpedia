-- Prove2me | Theorems.hex_e2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorMembership_capEntry_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorMembership.capEntry_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:02.580075+00:00
-- url     : https://prove2.me/theorems/e2e9445f-f1a0-5d1c-af72-c34523375970
-- title:
--   Capelli Minor Membership: cap Entry mem
-- statement:
--   The Capelli Minor Membership construction uses the cap Entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ListProdMemOfForall.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ListProdMemOfForall.lean#L20-L29

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_WhittakerZeroStatement
import Definitions.hex_29.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ListProdMemOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorMembership
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CapelliMinorMembership.capEntry_mem {n : ℕ} {E : Fin n → Fin n → Module.End ℂ M} {S : Submodule ℂ M}
    (hS : ∀ a b, ∀ x ∈ S, E a b x ∈ S) (t : ℂ) (a b : Fin n) :
    ∀ x ∈ S, Capelli.capEntry E t a b x ∈ S := by sorry
