-- Prove2me | Theorems.hex_f0.hex_a5.Thm_ReciprocityTheory_L2DbarEstimates_F_sq_eLpNorm_two
-- name    : ReciprocityTheory.L2DbarEstimates.F.sq_eLpNorm_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:39:21.734261+00:00
-- url     : https://prove2.me/theorems/f0a5013b-1a3e-509d-b516-e0ff187f0038
-- title:
--   F: sq e Lp Norm two
-- statement:
--   The F construction uses the sq e Lp Norm two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L212-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ExistsLintegralCompactLe.lean#L212-L216

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.sq_eLpNorm_two {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℂ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by sorry
