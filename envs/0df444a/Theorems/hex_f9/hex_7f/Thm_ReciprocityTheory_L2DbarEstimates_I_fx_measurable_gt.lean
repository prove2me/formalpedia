-- Prove2me | Theorems.hex_f9.hex_7f.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_measurable_gt
-- name    : ReciprocityTheory.L2DbarEstimates.I.fx_measurable_gt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:10:33.503064+00:00
-- url     : https://prove2.me/theorems/f97f63b5-e560-56fb-abdd-61da73d04615
-- title:
--   I: fx measurable gt
-- statement:
--   The I construction uses the fx measurable gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L398-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/LeviForms/FixedA.lean#L398-L409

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

theorem ReciprocityTheory.L2DbarEstimates.I.fx_measurable_gt {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (n : ℕ) (z : M → V n) (hz : IsLocalHomeomorph z)
    (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) (ph : M → ℝ) (r : ℝ) (c : M → ℂ)
    (W : M → Set M) (m : ℝ) (hS : (zeroSet n g).Finite) (hL : IsLocalData n g ph r W m) :
    Measurable (gt n z g c W) := by sorry
