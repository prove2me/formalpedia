-- Prove2me | Theorems.hex_f9.hex_ea.Thm_abstractPRMCh02V8_of_same_random_measure_law
-- name    : abstractPRMCh02V8_of_same_random_measure_law
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T09:36:04.696158+00:00
-- url     : https://prove2.me/theorems/f9eae91b-b189-5551-b179-f538100c1b7e
-- title:
--   abstractPRMCh02V8_of_same_random_measure_law
-- statement:
--   Automatically extracted helper theorem abstractPRMCh02V8_of_same_random_measure_law from oversized parent candidate ec30cd8b9a0158ea1ada9c17182c511c731f0871a7b2af1c1596247ae6286067.
-- source:
--   candidate-decomposition:8c62e710-e4a2-5833-b9b8-0e93bd654d47:ec30cd8b9a0158ea1ada9c17182c511c731f0871a7b2af1c1596247ae6286067

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem abstractPRMCh02V8_of_same_random_measure_law
    {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (m : Measure E) (N : Ω → Measure E) (M : Ω' → Measure E)
    (hN : Measurable N) (hM : Measurable M)
    (hLaw : Measure.map N P = Measure.map M Q)
    (hPRM : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q m M) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N := by sorry
