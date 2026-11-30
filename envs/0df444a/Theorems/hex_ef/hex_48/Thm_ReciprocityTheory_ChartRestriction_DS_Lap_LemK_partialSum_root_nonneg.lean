-- Prove2me | Theorems.hex_ef.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_root_nonneg
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.partialSum_root_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:49:09.656055+00:00
-- url     : https://prove2.me/theorems/ef48622f-a652-5516-aaf8-809154d24699
-- title:
--   Lem K: partial Sum root nonneg
-- statement:
--   The Lem K construction uses the partial Sum root nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootNonneg.lean#L40-L47

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.partialSum_root_nonneg {a b : Fin n} (hab : a < b) (k : ℕ) : 0 ≤ kirrPs k (root a b) := by sorry
