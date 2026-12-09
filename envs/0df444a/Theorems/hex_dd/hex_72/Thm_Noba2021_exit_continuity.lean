-- Prove2me | Theorems.hex_dd.hex_72.Thm_Noba2021_exit_continuity
-- name    : Noba2021.exit_continuity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:29:40.517616+00:00
-- url     : https://prove2.me/theorems/dd720d18-0604-5fd5-8c35-048b82505757
-- title:
--   Remark 2.2: regularity of the exit transforms
-- statement:
--   For positive discount and upper barrier, the discounted upper-exit transform is increasing in initial reserve and the lower-exit transform decreasing. Both are continuous relative to the closed reserve interval almost everywhere. In unbounded variation both are continuous on the entire interval.
-- source:
--   Noba (2021), arXiv:1908.05906, Remark 2.2, p. 4.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem exit_continuity {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (a : ℝ) (ha : 0 < a) :
  Monotone (phiUp M q a) ∧ Antitone (phiDown M q a) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 a), ContinuousWithinAt (phiUp M q a) (Icc 0 a) x ∧ ContinuousWithinAt (phiDown M q a) (Icc 0 a) x) ∧
    (¬ BV M → ContinuousOn (phiUp M q a) (Icc 0 a) ∧ ContinuousOn (phiDown M q a) (Icc 0 a)) := by
  sorry

end Noba2021
