-- Prove2me | Theorems.hex_e1.hex_c6.Thm_PositivityTheory_Rg_Rsw_L_LCfRel_integral_tsum_dom
-- name    : PositivityTheory.Rg.Rsw.L.LCfRel.integral_tsum_dom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:18.459201+00:00
-- url     : https://prove2.me/theorems/e1c6b1e4-2e74-5e67-8593-9ee69d03b59c
-- title:
--   LCf Rel: integral tsum dom
-- statement:
--   The LCf Rel construction uses the integral tsum dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L95-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LCfRelA.lean#L95-L114

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel

theorem PositivityTheory.Rg.Rsw.L.LCfRel.integral_tsum_dom {ι α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (F : ι → α → ℂ) (u : ι → ℝ) (hu : Summable u) (hF : ∀ i a, ‖F i a‖ ≤ u i)
    (hm : ∀ i, AEStronglyMeasurable (F i) μ) :
    ∫ a, ∑' i, F i a ∂μ = ∑' i, ∫ a, F i a ∂μ := by sorry
