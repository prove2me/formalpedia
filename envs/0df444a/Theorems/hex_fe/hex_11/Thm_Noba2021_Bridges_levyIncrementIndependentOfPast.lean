-- Prove2me | Theorems.hex_fe.hex_11.Thm_Noba2021_Bridges_levyIncrementIndependentOfPast
-- name    : Noba2021.Bridges.levyIncrementIndependentOfPast
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:29:11.307615+00:00
-- url     : https://prove2.me/theorems/fe115339-acd1-5145-a921-58d1c1b5d7bf
-- title:
--   Deterministic future increments are independent of past variables
-- statement:
--   Apply whole-path strong Markov at a constant stopping time and project the future coordinate.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyIncrementIndependentOfPast {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (s d : ℝ≥0) (g : Ω → ℝ) (hg : Measurable[F s] g) :
    IndepFun g (fun ω => M.X (s+d) ω-M.X s ω) P := by sorry
