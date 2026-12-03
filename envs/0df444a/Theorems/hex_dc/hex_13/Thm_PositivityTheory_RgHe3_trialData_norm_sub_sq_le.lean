-- Prove2me | Theorems.hex_dc.hex_13.Thm_PositivityTheory_RgHe3_trialData_norm_sub_sq_le
-- name    : PositivityTheory.RgHe3.trialData.norm_sub_sq_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:21:55.965167+00:00
-- url     : https://prove2.me/theorems/dc133c69-646f-54cd-8c48-0c69ea772490
-- title:
--   trial Data: norm sub sq le
-- statement:
--   The trial Data construction uses the norm sub sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L26-L30

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c5.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_NormDifferenceBounds_TrialOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.trialData

theorem PositivityTheory.RgHe3.trialData.norm_sub_sq_le {V : Type} [SeminormedAddCommGroup V] (p q : V) :
    ‖p - q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by sorry
