-- Prove2me | Theorems.hex_fc.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sT_sES
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.sT_sES
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:41:31.901457+00:00
-- url     : https://prove2.me/theorems/fc9bde78-6ca9-5e80-b14b-c8d479405427
-- title:
--   Lem K: s T s ES
-- statement:
--   The Lem K construction uses the s T s ES property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensorActionApplyDual.lean#L77-L93

import Definitions.hex_f3.hex_0a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_MemEigenTensorSpaceIff
import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.sT_sES (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M) (x : KS (n := n) V) :
    sT E V (sES V x) = eeV E (sT E V x) := by sorry
