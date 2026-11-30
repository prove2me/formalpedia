-- Prove2me | Theorems.hex_dc.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_UJset_allPos_eq_Kset
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.UJset_allPos_eq_Kset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:38:14.458463+00:00
-- url     : https://prove2.me/theorems/dc9a02b6-8415-59d7-951c-731966ac8d7d
-- title:
--   HW: UJset all Pos eq Kset
-- statement:
--   The HW construction uses the UJset all Pos eq Kset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/HWExists.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/HWExists.lean#L16-L28

import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7

theorem ReciprocityTheory.ChartRestriction.DS.HW.UJset_allPos_eq_Kset (k : ℕ) :
    Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k) = Formalism.REAL.Kset (Formalism.MainNotions.S.allPos k) := by sorry
