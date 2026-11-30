-- Prove2me | Theorems.hex_f5.hex_23.Thm_GlobalTheory_L2Kaehler_isComplete_of_compact_balls
-- name    : GlobalTheory.L2Kaehler.isComplete_of_compact_balls
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:11.004661+00:00
-- url     : https://prove2.me/theorems/f52363cf-21cc-5141-87e9-10cf0a95f63c
-- title:
--   L2 Kaehler: is Complete of compact balls
-- statement:
--   The L2 Kaehler construction uses the is Complete of compact balls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L133-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L133-L141

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]

theorem GlobalTheory.L2Kaehler.isComplete_of_compact_balls (A : WeightedAtlas n Y ι La)
    (H : ι → Y → Matrix (Fin n) (Fin n) ℂ) {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ x, ∃ K, IsCompact K ∧ ∀ y, lengthDist A H x y < r → y ∈ K) : IsComplete A H := by sorry
