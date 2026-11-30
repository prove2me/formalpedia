-- Prove2me | Theorems.hex_df.hex_df.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_not_cdom
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.fh_not_cdom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:28:20.609116+00:00
-- url     : https://prove2.me/theorems/dfdf8793-2819-58a8-a9c9-fe669f798793
-- title:
--   HW: fh not cdom
-- statement:
--   The HW construction uses the fh not cdom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/FromHCB.lean#L52-L71

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.HW.fh_not_cdom {Λ : Fin k → ℝ} {a b : Fin k} (hab : a < b) :
    ¬ Formalism.MainNotions.S.CDom (fun _ : Fin k => true) (Λ + Pi.single a 1 - Pi.single b 1) Λ := by sorry
