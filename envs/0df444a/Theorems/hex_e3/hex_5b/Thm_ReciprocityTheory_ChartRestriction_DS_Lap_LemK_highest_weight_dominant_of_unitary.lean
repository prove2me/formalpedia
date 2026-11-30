-- Prove2me | Theorems.hex_e3.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_highest_weight_dominant_of_unitary
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.highest_weight_dominant_of_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:40:43.951668+00:00
-- url     : https://prove2.me/theorems/e35b41a8-439d-5c72-9841-3d9bebc1f9b9
-- title:
--   Lem K: highest weight dominant of unitary
-- statement:
--   The Lem K construction uses the highest weight dominant of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsIrreducibleHighestWeightSubmodule.lean#L27-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ExistsIrreducibleHighestWeightSubmodule.lean#L27-L45

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_7a.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerOrth
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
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
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {ε : Fin n → Bool}
  {A : Fin n → Fin n → Module.End ℂ X}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.highest_weight_dominant_of_unitary (hA : IsGlRep A) (hU : IsKUnitary ε A) {ν : Fin n → ℝ} {y : X}
    (hy : IsKHWVec ε A ν y) (hy0 : y ≠ 0) {a b : Fin n} (hab : a < b) (he : ε a = ε b) :
    ν b ≤ ν a := by sorry
