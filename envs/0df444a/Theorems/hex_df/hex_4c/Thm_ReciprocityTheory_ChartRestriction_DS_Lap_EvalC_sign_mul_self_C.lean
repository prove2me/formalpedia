-- Prove2me | Theorems.hex_df.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_sign_mul_self_C
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.sign_mul_self_C
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:25.673806+00:00
-- url     : https://prove2.me/theorems/df4c3e8c-da6d-536b-a123-8e0f01fcfbbd
-- title:
--   Eval C: sign mul self C
-- statement:
--   The Eval C construction uses the sign mul self C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L25-L27

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.sign_mul_self_C {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℂ) * ((Equiv.Perm.sign σ : ℤˣ) : ℂ) = 1 := by sorry
