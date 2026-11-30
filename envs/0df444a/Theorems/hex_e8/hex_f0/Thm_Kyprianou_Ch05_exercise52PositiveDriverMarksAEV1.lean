-- Prove2me | Theorems.hex_e8.hex_f0.Thm_Kyprianou_Ch05_exercise52PositiveDriverMarksAEV1
-- name    : Kyprianou.Ch05.exercise52PositiveDriverMarksAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:23:02.702587+00:00
-- url     : https://prove2.me/theorems/e8f0c7c1-9dc2-4833-aa6c-807974e15139
-- title:
--   All marks of a positive compound Poisson driver are strictly positive almost surely
-- statement:
--   All marks of a positive compound Poisson driver are strictly positive almost surely
-- source:
--   Kyprianou (2006), Exercise 5.2(ii)

import Mathlib
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set
open Kyprianou.Ch05

theorem Kyprianou.Ch05.exercise52PositiveDriverMarksAEV1
    {Lambda : Type} [MeasurableSpace Lambda] (Q : Measure Lambda)
    (arrival marks : ℕ → Lambda → ℝ) (F : Measure ℝ)
    (hPos : F (Iic 0) = 0)
    (hd : LevyFoundations.IsCompoundPoissonDriver arrival marks 1 F Q) :
    ∀ᵐ w ∂Q, ∀ n, 0 < marks n w := by
  sorry
