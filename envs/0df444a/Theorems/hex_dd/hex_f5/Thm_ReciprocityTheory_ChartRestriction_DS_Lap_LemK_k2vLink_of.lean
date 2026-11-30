-- Prove2me | Theorems.hex_dd.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2vLink_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2vLink_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:04:24.826327+00:00
-- url     : https://prove2.me/theorems/ddf5138d-2fb4-50dd-88e8-7b5895c6b304
-- title:
--   Lem K: k2v Link of
-- statement:
--   The Lem K construction uses the k2v Link of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/RightHolPowerDetDiag.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/RightHolPowerDetDiag.lean#L28-L34

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_19.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferStatement
import Definitions.hex_e7.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PsiDatum
import Definitions.hex_86.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolPowerDetDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2vLink_of (hPD : PsiDatumStatement) (n : ℕ) : LowestKTypeLink n := by sorry
