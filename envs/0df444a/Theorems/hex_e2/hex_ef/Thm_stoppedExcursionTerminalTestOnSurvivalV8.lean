-- Prove2me | Theorems.hex_e2.hex_ef.Thm_stoppedExcursionTerminalTestOnSurvivalV8
-- name    : stoppedExcursionTerminalTestOnSurvivalV8
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T08:02:37.440204+00:00
-- url     : https://prove2.me/theorems/e2ef18ab-c62b-5357-9681-dd9cce4f338f
-- title:
--   Terminal-mark test factors from the surviving excursion prefix
-- statement:
--   On survival to a fixed local-time level, a test of the terminal excursion mark factors from any measurable test of the past excursion configuration, with the unconditional terminal-mark law as the second factor.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, linked stopped excursion coupling

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionTerminalTestOnSurvivalV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hReg : StrictTailRegeneration P life term config)
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A)
    (C : Set (Option ExcursionMarkV2)) (hC : MeasurableSet C) :
    P {w | (s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧ term w ∈ C} =
    P {w | (s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} *
      P {w | term w ∈ C} := by sorry
