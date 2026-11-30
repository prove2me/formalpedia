-- Prove2me | Theorems.hex_fd.hex_fa.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_norm_gt_le
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_norm_gt_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:36.006134+00:00
-- url     : https://prove2.me/theorems/fdfa1c57-32a7-5599-95de-1b9b083a1c51
-- title:
--   I: fx norm gt le
-- statement:
--   The I construction uses the fx norm gt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L390-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L390-L396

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_norm_gt_le {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (c : M → ℂ) (W : M → Set M) (hS : (zeroSet n g).Finite) (x : M) :
    ‖gt n z g c W x‖ ≤ ∑ q ∈ hS.toFinset, ‖c q‖ * ‖jac n z g x‖ := by sorry
