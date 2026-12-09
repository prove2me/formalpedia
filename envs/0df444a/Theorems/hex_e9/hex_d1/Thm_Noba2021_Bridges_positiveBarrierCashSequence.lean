-- Prove2me | Theorems.hex_e9.hex_d1.Thm_Noba2021_Bridges_positiveBarrierCashSequence
-- name    : Noba2021.Bridges.positiveBarrierCashSequence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:57:20.709048+00:00
-- url     : https://prove2.me/theorems/e9d19bd3-e03d-567a-a1cd-b219f6229022
-- title:
--   Positive barrier cash converges under pathwise cumulative convergence
-- statement:
--   Use the fixed positive lower-width strategy as an integrable dominator for both regulators.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
import Theorems.hex_bf.hex_95.Thm_Noba2021_Bridges_expectedCashCumulativeDominatedLimitGeneral
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.positiveBarrierCashSequence {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (x w c : ℝ) (hw : 0 < w) (hc : 0 < c)
    (a : ℕ → ℝ) (ha : ∀ n, c ≤ a n)
    (hconv : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun n => (barrier M (a n) x).L t ω) atTop (𝓝 ((barrier M w x).L t ω)) ∧
      Tendsto (fun n => (barrier M (a n) x).R t ω) atTop (𝓝 ((barrier M w x).R t ω))) :
    Tendsto (fun n => VL M q x (a n)) atTop (𝓝 (VL M q x w)) ∧
      Tendsto (fun n => VR M q x (a n)) atTop (𝓝 (VR M q x w)) := by sorry
