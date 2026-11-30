-- Prove2me | Theorems.hex_dd.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_cone_norm
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.cone_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:49:39.114565+00:00
-- url     : https://prove2.me/theorems/ddd13d7e-e9ca-5107-b968-67fec793ed53
-- title:
--   Lem K: cone norm
-- statement:
--   The Lem K construction uses the cone norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ConeNorm.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ConeNorm.lean#L40-L50

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_01.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ConeNorm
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.cone_norm (n : ℕ) : ConeNormStatement n := by sorry
