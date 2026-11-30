-- Prove2me | Theorems.hex_dc.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_pm_filter_pole
-- name    : ReciprocityTheory.ChartRestriction.DS.pm_filter_pole
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T17:03:51.091959+00:00
-- url     : https://prove2.me/theorems/dc396812-93d3-5ef0-a36e-b59231f0060f
-- title:
--   DS: pm filter pole
-- statement:
--   The DS construction uses the pm filter pole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PoleMatchA.lean#L153-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/PoleMatchA.lean#L153-L156

import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_be.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_MomentMatch
import Definitions.hex_d5.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_PoleMatchA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory

theorem ReciprocityTheory.ChartRestriction.DS.pm_filter_pole (dual : Bool) {lam : Fin n → ℝ} (hl : StrictAnti lam) (s : Fin n) :
    univ.filter (fun s' => poleF dual lam s' = poleF dual lam s) = {s} := by sorry
