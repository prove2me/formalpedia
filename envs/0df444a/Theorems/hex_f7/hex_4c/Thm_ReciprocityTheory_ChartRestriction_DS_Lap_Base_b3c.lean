-- Prove2me | Theorems.hex_f7.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_b3c
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.b3c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:32:00.169955+00:00
-- url     : https://prove2.me/theorems/f74cb622-874b-5b3f-9c95-b8ffa78a7e2f
-- title:
--   Base: b3c
-- statement:
--   The Base construction uses the b3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L179-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NormMatrixTripleProductLe.lean#L179-L191

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_cc.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NormMatrixTripleProductLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ConjugationTaylorBound

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.b3c : ConjugationSecondOrderBound := by sorry
