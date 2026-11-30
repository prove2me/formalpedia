-- Prove2me | Theorems.hex_f9.hex_45.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_differentiableOn_wd
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_differentiableOn_wd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:18:30.40281+00:00
-- url     : https://prove2.me/theorems/f9457178-b5fa-56fd-b289-ca137e70823b
-- title:
--   I: fx differentiable On wd
-- statement:
--   The I construction uses the fx differentiable On wd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L108-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L108-L243

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.I.fx_differentiableOn_wd {n : ℕ} (j : Fin n) (h : V n → ℂ) (U : Set (V n)) (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (wd n j h) U := by sorry
