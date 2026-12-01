-- Prove2me | Theorems.hex_ec.hex_29.Thm_Kyprianou_Ch06_Bridges_expSurvivalNNAddV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalNNAddV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:28:50.891535+00:00
-- url     : https://prove2.me/theorems/ec296c53-072b-5e76-a556-83d4ec1276e1
-- title:
--   Exponential survival adds over NNReal labels
-- statement:
--   NNReal-label version of survival multiplicativity, casting s+t to Real. Needed to apply survival semigroup at local-time labels in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, NNReal survival semigroup for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalNNAddV2
    (q : Real) (s t : NNReal) : ENNReal.ofReal (Real.exp (-q * ((s + t : NNReal) : Real))) =
    ENNReal.ofReal (Real.exp (-q * (s : Real))) * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by sorry
