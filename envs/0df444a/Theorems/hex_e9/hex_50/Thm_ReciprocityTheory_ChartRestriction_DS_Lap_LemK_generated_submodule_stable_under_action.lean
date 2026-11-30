-- Prove2me | Theorems.hex_e9.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_generated_submodule_stable_under_action
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.generated_submodule_stable_under_action
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:17:48.631052+00:00
-- url     : https://prove2.me/theorems/e950a2c9-1bc7-4899-95c0-e0dc98d8ddc2
-- title:
--   Lem K: generated submodule stable under action
-- statement:
--   The Lem K construction uses the generated submodule stable under action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/GeneratedSubmoduleStableUnderAction.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/GeneratedSubmoduleStableUnderAction.lean#L63-L68

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_60.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalMemInvariantSubmodule
import Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.generated_submodule_stable_under_action (V : Submodule ℂ M) (a b : Fin n) {v : M} (hv : v ∈ genSub E V) :
    E a b v ∈ genSub E V := by sorry
